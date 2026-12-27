"""Clean from-scratch Lean 4.33.1 build, hygiene check, axiom audit, and Python diagnostics for Round 27."""
from __future__ import annotations

from datetime import datetime, timezone
from pathlib import Path
import heapq
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time


HERE = Path(__file__).resolve().parent
BUNDLE_LEAN = HERE.parents[1] / "release_bundle" / "lean"
R27_MODULES = ("H1PrefixCount", "H1Balance", "H1MirrorCohort", "H1ThirdLock")

ALLOWED_AXIOM_SIGNATURES = {
    "",
    "propext",
    "propext, Quot.sound",
    "propext, Classical.choice, Quot.sound",
}
FORBIDDEN_TOKEN = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
DEBUG_DIRECTIVE = re.compile(r"^\s*#(check|eval|print)\b", re.MULTILINE)
IMPORT_RE = re.compile(r"^import\s+(\S+)", re.MULTILINE)
NAMESPACE_RE = re.compile(r"^namespace\s+(\S+)", re.MULTILINE)
THEOREM_RE = re.compile(r"^theorem\s+(\S+)", re.MULTILINE)


def find_lean() -> Path:
    override = os.environ.get("LEAN")
    if override and Path(override).is_file():
        return Path(override)
    toolchain_bin = (
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.33.1" / "bin"
    )
    for exe in ("lean.exe", "lean"):
        cand = toolchain_bin / exe
        if cand.is_file():
            return cand
    on_path = shutil.which("lean")
    if on_path:
        return Path(on_path)
    raise FileNotFoundError("Lean 4.33.1 executable not found")


def collect_needed_modules() -> tuple[dict[str, Path], list[str]]:
    src_map: dict[str, Path] = {}
    for p in BUNDLE_LEAN.glob("H1*.lean"):
        src_map[p.stem] = p
    for m in R27_MODULES:
        p = HERE / f"{m}.lean"
        if not p.is_file():
            raise FileNotFoundError(f"Missing R27 module: {p}")
        src_map[m] = p

    needed: set[str] = set()
    deps: dict[str, list[str]] = {}
    stack = list(R27_MODULES)
    while stack:
        cur = stack.pop()
        if cur in needed:
            continue
        needed.add(cur)
        text = src_map[cur].read_text(encoding="utf-8-sig")
        cur_deps = [d for d in IMPORT_RE.findall(text) if d in src_map]
        deps[cur] = cur_deps
        for d in cur_deps:
            if d not in needed:
                stack.append(d)

    # Topological sort
    indeg = {m: len(deps[m]) for m in needed}
    rev: dict[str, list[str]] = {m: [] for m in needed}
    for m, ds in deps.items():
        for d in ds:
            rev[d].append(m)
    heap = [m for m, deg in indeg.items() if deg == 0]
    heapq.heapify(heap)
    order: list[str] = []
    while heap:
        u = heapq.heappop(heap)
        order.append(u)
        for v in rev[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                heapq.heappush(heap, v)
    if len(order) != len(needed):
        raise RuntimeError("Cyclic dependency detected")
    return src_map, order


def main() -> int:
    lean_only = "--lean-only" in sys.argv
    cache_dir: str | None = None
    if "--cache-dir" in sys.argv:
        cidx = sys.argv.index("--cache-dir")
        if cidx + 1 < len(sys.argv):
            cache_dir = sys.argv[cidx + 1]
    started = time.perf_counter()
    log_path = HERE / "verification.log"
    lines: list[str] = []

    def emit(msg: str = "") -> None:
        print(msg, flush=True)
        lines.append(msg)

    emit("A177356 H1 — Round 27 Clean Verification & Axiom Audit")
    emit("Started (UTC): " + datetime.now(timezone.utc).isoformat(timespec="seconds"))

    # 1. Static source hygiene check on all R27 modules
    emit("\n=== STATIC HYGIENE CHECKS (R27 MODULES) ===")
    public_theorems: list[str] = []
    for m in R27_MODULES:
        p = HERE / f"{m}.lean"
        text = p.read_text(encoding="utf-8-sig")
        bad = FORBIDDEN_TOKEN.findall(text)
        dbg = DEBUG_DIRECTIVE.findall(text)
        if bad or dbg:
            raise RuntimeError(f"Hygiene failure in {m}.lean: forbidden={bad}, debug={dbg}")
        ns_match = NAMESPACE_RE.search(text)
        if not ns_match:
            raise RuntimeError(f"Missing namespace in {m}.lean")
        ns = ns_match.group(1)
        thms = THEOREM_RE.findall(text)
        for t in thms:
            public_theorems.append(f"{ns}.{t}")
        emit(f"STATIC PASS {m}.lean (namespace={ns}, public_theorems={len(thms)})")

    lean = find_lean()
    emit("\nLean executable: " + str(lean))
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1")
    ver = subprocess.run([str(lean), "--version"], env=env, capture_output=True, text=True, encoding="utf-8")
    ver.check_returncode()
    ver_line = ver.stdout.strip().splitlines()[0]
    emit(ver_line)
    if "4.33.1" not in ver_line:
        raise RuntimeError(f"Expected Lean 4.33.1, got {ver_line}")

    src_map, build_order = collect_needed_modules()
    emit(f"Topological build closure: {len(build_order)} modules ({len(build_order) - len(R27_MODULES)} trunk + {len(R27_MODULES)} R27)")

    import contextlib
    if cache_dir:
        Path(cache_dir).mkdir(parents=True, exist_ok=True)
        ctx = contextlib.nullcontext(cache_dir)
    else:
        ctx = tempfile.TemporaryDirectory(prefix="H1_R27_")

    with ctx as tmp:
        env["LEAN_PATH"] = tmp
        emit("\n=== CLEAN FROM-SCRATCH COMPILATION ===" if not cache_dir else f"\n=== CACHED COMPILATION ({tmp}) ===")
        failed_mods: set[str] = set()
        for idx, mod in enumerate(build_order, 1):
            t0 = time.perf_counter()
            src_file = src_map[mod]
            text_mod = src_file.read_text(encoding="utf-8-sig")
            mod_deps = [d for d in IMPORT_RE.findall(text_mod) if d in src_map]
            if any(d in failed_mods for d in mod_deps):
                failed_mods.add(mod)
                emit(f"SKIPPED [{idx:02d}/{len(build_order):02d}] {mod} (failed dependency)")
                continue
            out_olean = Path(tmp) / f"{mod}.olean"
            if cache_dir and mod not in R27_MODULES and out_olean.is_file():
                continue
            proc = subprocess.run(
                [str(lean), "-j", "2", "-o", str(out_olean), str(src_file)],
                cwd=src_file.parent,
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
            )
            dt = time.perf_counter() - t0
            if proc.returncode != 0 or proc.stdout.strip() or proc.stderr.strip():
                failed_mods.add(mod)
                emit(f"FAILED [{idx:02d}/{len(build_order):02d}] {mod}: rc={proc.returncode}")
                if proc.stdout:
                    emit(proc.stdout.rstrip())
                if proc.stderr:
                    emit(proc.stderr.rstrip())
            elif mod in R27_MODULES:
                emit(f"[{idx:02d}/{len(build_order):02d}] R27 PASS {mod}.lean ({dt:.2f}s, 0 warnings, 0 stdout)")
        if failed_mods:
            raise RuntimeError(f"Compilation failed or emitted warnings on: {sorted(failed_mods)}")
        emit(f"All {len(build_order)} modules compiled cleanly with 0 warnings.")

        # 3. Axiom audit on all public R27 theorems
        emit(f"\n=== AXIOM AUDIT ({len(public_theorems)} PUBLIC R27 THEOREMS) ===")
        audit_src = "\n".join([f"import {m}" for m in R27_MODULES]) + "\n\n" + "\n".join(
            [f"#print axioms {thm}" for thm in public_theorems]
        ) + "\n"
        audit_file = Path(tmp) / "AuditR27.lean"
        audit_file.write_text(audit_src, encoding="utf-8")
        aproc = subprocess.run(
            [str(lean), str(audit_file)],
            cwd=tmp,
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        if aproc.returncode != 0 or aproc.stderr.strip():
            emit(aproc.stdout)
            emit(aproc.stderr)
            raise RuntimeError("Axiom audit compilation failed")
        audit_lines = [ln.strip() for ln in aproc.stdout.splitlines() if ln.strip()]
        if len(audit_lines) != len(public_theorems):
            raise RuntimeError(f"Expected {len(public_theorems)} axiom lines, got {len(audit_lines)}")
        for ln in audit_lines:
            emit("  " + ln)
            if "does not depend on any axioms" in ln:
                sig = ""
            elif "depends on axioms: [" in ln:
                sig = ln.split("depends on axioms: [", 1)[1].rstrip("]")
            else:
                raise RuntimeError(f"Unrecognized axiom line: {ln}")
            if sig not in ALLOWED_AXIOM_SIGNATURES:
                raise RuntimeError(f"Disallowed axiom signature: {ln}")

    if not lean_only:
        emit("\n=== PYTHON EXACT DIAGNOSTICS ===")
        dproc = subprocess.run(
            [sys.executable, str(HERE / "r27_diagnostics.py")],
            cwd=HERE,
            capture_output=True,
            text=True,
            encoding="utf-8",
        )
        if dproc.returncode != 0:
            emit(dproc.stdout)
            emit(dproc.stderr)
            raise RuntimeError("Python diagnostics failed")
        for ln in dproc.stdout.strip().splitlines():
            emit(ln)

    elapsed = time.perf_counter() - started
    emit(f"\nRESULT: PASS ({len(R27_MODULES)}/4 clean R27 modules, 0 warnings, {len(public_theorems)}/{len(public_theorems)} axiom checks, {elapsed:.2f}s)")
    log_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
