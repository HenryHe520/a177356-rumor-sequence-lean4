from __future__ import annotations

from collections import Counter, defaultdict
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


EXPECTED_MODULES = 52
EXPECTED_THEOREMS = 417
ALLOWED_AXIOM_SIGNATURES = {
    "",  # no axioms
    "propext",
    "propext, Quot.sound",
    "propext, Classical.choice, Quot.sound",
}
FORBIDDEN_TOKEN = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
DEBUG_DIRECTIVE = re.compile(r"^\s*#(check|eval|print)\b")
IMPORT_RE = re.compile(r"^import\s+(\S+)", re.MULTILINE)
NAMESPACE_RE = re.compile(r"^namespace\s+(\S+)", re.MULTILINE)
THEOREM_RE = re.compile(r"^theorem\s+(\S+)", re.MULTILINE)

ROOT = Path(__file__).resolve().parent
BUNDLE = ROOT.parent
SRC = BUNDLE / "lean"


def find_lean() -> Path:
    override = os.environ.get("LEAN")
    if override:
        candidate = Path(override)
        if candidate.is_file():
            return candidate
        raise FileNotFoundError(f"LEAN={override} is not a file")
    toolchain_bin = (
        Path.home() / ".elan" / "toolchains" / "leanprover--lean4---v4.33.1" / "bin"
    )
    for executable in ("lean.exe", "lean"):
        candidate = toolchain_bin / executable
        if candidate.is_file():
            return candidate
    on_path = shutil.which("lean")
    if on_path:
        return Path(on_path)
    raise FileNotFoundError(
        "Lean 4.33.1 not found; install it with elan or set the LEAN environment variable"
    )


LEAN = find_lean()


def main() -> int:
    started = time.perf_counter()
    log_handle = (ROOT / "rebuild.log").open("w", encoding="utf-8", newline="\n")

    def emit(line: str = "") -> None:
        print(line, flush=True)
        log_handle.write(line + "\n")
        log_handle.flush()

    def emit_block(text: str) -> None:
        if not text:
            return
        print(text, end="", flush=True)
        log_handle.write(text)
        if not text.endswith("\n"):
            log_handle.write("\n")
        log_handle.flush()

    try:
        emit("H1 release_bundle clean audit")
        emit("Started (UTC): " + datetime.now(timezone.utc).isoformat(timespec="seconds"))
        emit("Lean executable: " + str(LEAN))
        if not LEAN.is_file():
            raise FileNotFoundError(f"Lean 4.33.1 executable not found: {LEAN}")

        version_proc = subprocess.run(
            [str(LEAN), "--version"],
            cwd=SRC,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
        version_output = version_proc.stdout.decode("utf-8", errors="replace").strip()
        version_line = version_output.splitlines()[0] if version_output else ""
        emit(version_line)
        assert version_proc.returncode == 0, "lean --version failed"
        assert re.search(r"Lean \(version 4\.33\.1,", version_line), (
            "Expected Lean 4.33.1, got: " + version_line
        )

        files = sorted(
            p
            for p in SRC.iterdir()
            if p.is_file() and p.name.startswith("H1") and p.suffix == ".lean"
        )
        emit(f"Scanned Lean modules: {len(files)}")
        assert len(files) == EXPECTED_MODULES, f"Expected {EXPECTED_MODULES} modules, found {len(files)}"

        modules = [p.stem for p in files]
        known_modules = set(modules)
        sources: dict[str, str] = {}
        static_failures: list[str] = []
        directive_modules: list[str] = []
        token_hits = 0
        directive_hits = 0

        emit("")
        emit("=== STATIC SOURCE CHECKS ===")
        for p in files:
            text = p.read_text(encoding="utf-8-sig")
            sources[p.stem] = text
            bad_tokens = FORBIDDEN_TOKEN.findall(text)
            directives: list[tuple[int, str]] = []
            for lineno, line in enumerate(text.splitlines(), 1):
                if DEBUG_DIRECTIVE.match(line):
                    directives.append((lineno, line.strip()))
            token_hits += len(bad_tokens)
            directive_hits += len(directives)
            if bad_tokens or directives:
                static_failures.append(p.stem)
                if directives:
                    directive_modules.append(p.stem)
                emit(
                    f"STATIC FAIL {p.name}: forbidden_tokens={bad_tokens} "
                    f"line_start_debug_directives={len(directives)}"
                )
                for lineno, line in directives:
                    emit(f"  {p.name}:{lineno}: {line}")
            else:
                emit(f"STATIC PASS {p.name}")
        emit(
            f"Static summary: modules={len(files)}, forbidden_token_hits={token_hits}, "
            f"line_start_debug_directive_hits={directive_hits}, "
            f"failing_files={len(static_failures)}"
        )

        # Build the local dependency graph and a deterministic topological order.
        dependencies: dict[str, set[str]] = {}
        unknown_local: list[tuple[str, list[str]]] = []
        for stem in modules:
            imports = set(IMPORT_RE.findall(sources[stem]))
            missing = sorted(x for x in imports if x.startswith("H1") and x not in known_modules)
            if missing:
                unknown_local.append((stem, missing))
            dependencies[stem] = imports & known_modules
        assert not unknown_local, f"Unknown local imports: {unknown_local}"

        indegree = {stem: len(dependencies[stem]) for stem in modules}
        children: dict[str, list[str]] = defaultdict(list)
        for stem in modules:
            for dep in dependencies[stem]:
                children[dep].append(stem)
        ready = [stem for stem in modules if indegree[stem] == 0]
        heapq.heapify(ready)
        build_order: list[str] = []
        while ready:
            stem = heapq.heappop(ready)
            build_order.append(stem)
            for child in children[stem]:
                indegree[child] -= 1
                if indegree[child] == 0:
                    heapq.heappush(ready, child)
        assert len(build_order) == len(modules), "Dependency cycle or unresolved module"
        emit("Topological build order: " + " -> ".join(build_order))

        # Public theorems: column-zero `theorem` declarations in each module namespace.
        declarations: list[str] = []
        declarations_by_module: dict[str, list[str]] = {}
        for stem in build_order:
            namespaces = NAMESPACE_RE.findall(sources[stem])
            assert len(namespaces) == 1, f"{stem}: expected one namespace, got {namespaces}"
            namespace = namespaces[0]
            theorems = THEOREM_RE.findall(sources[stem])
            qualified = [namespace + "." + theorem for theorem in theorems]
            declarations_by_module[stem] = qualified
            declarations.extend(qualified)
        emit(
            f"Public theorem declarations discovered: {len(declarations)} "
            f"(unique: {len(set(declarations))})"
        )
        assert len(declarations) == EXPECTED_THEOREMS, (
            f"Expected {EXPECTED_THEOREMS} public theorems, found {len(declarations)}"
        )
        assert len(set(declarations)) == EXPECTED_THEOREMS, "Duplicate qualified theorem names"

        with tempfile.TemporaryDirectory(prefix="H1_release_") as tmp_name:
            tmp = Path(tmp_name)
            emit(f"Fresh temporary build directory: {tmp}")
            assert not list(tmp.glob("*.olean")), "Temporary build directory is not clean"
            for p in files:
                shutil.copy2(p, tmp / p.name)

            def lean_call(*args: str) -> tuple[int, str, bytes]:
                env = os.environ.copy()
                env["LEAN_PATH"] = str(tmp)
                proc = subprocess.run(
                    [str(LEAN), *args],
                    cwd=tmp,
                    env=env,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                )
                raw = proc.stdout
                return proc.returncode, raw.decode("utf-8", errors="replace"), raw

            emit("")
            emit("=== CLEAN FROM-SCRATCH MODULE BUILD ===")
            warning_total = 0
            nonempty_output: list[str] = []
            returncode_failures: list[str] = []
            for index, stem in enumerate(build_order, 1):
                for dep in sorted(dependencies[stem]):
                    assert (tmp / (dep + ".olean")).is_file(), (
                        f"{stem}: dependency {dep}.olean is missing before compilation"
                    )
                module_started = time.perf_counter()
                rc, output, _ = lean_call("-o", stem + ".olean", stem + ".lean")
                module_elapsed = time.perf_counter() - module_started
                warnings = output.count("warning:")
                warning_total += warnings
                if rc != 0:
                    returncode_failures.append(stem)
                if output:
                    nonempty_output.append(stem)
                emit(
                    f"[{index:02d}/{len(build_order)}] {stem}: returncode={rc} "
                    f"warnings={warnings} stdout_bytes={len(output.encode('utf-8'))} "
                    f"elapsed={module_elapsed:.3f}s"
                )
                if output:
                    emit(f"--- BEGIN compiler output: {stem}.lean ---")
                    emit_block(output)
                    emit(f"--- END compiler output: {stem}.lean ---")
                assert (tmp / (stem + ".olean")).is_file(), f"{stem}: missing output olean"

            emit("")
            emit("=== AXIOM AUDIT ===")
            audit_lines = [f"import {stem}" for stem in sorted(modules)]
            audit_lines.extend("#print axioms " + name for name in declarations)
            audit_text = "\n".join(audit_lines) + "\n"
            (tmp / "Audit.lean").write_bytes(audit_text.encode("utf-8"))
            (ROOT / "Audit.lean").write_bytes(audit_text.encode("utf-8"))
            emit(
                f"Generated Audit.lean: {len(declarations)} #print axioms queries "
                f"over {len(modules)} imported modules"
            )

            audit_started = time.perf_counter()
            audit_rc, audit_output, audit_raw = lean_call("Audit.lean")
            audit_elapsed = time.perf_counter() - audit_started
            (ROOT / "Audit.log").write_bytes(audit_raw)
            audit_warnings = audit_output.count("warning:")
            emit(
                f"Audit.lean: returncode={audit_rc} warnings={audit_warnings} "
                f"output_bytes={len(audit_raw)} elapsed={audit_elapsed:.3f}s"
            )

            # Parse one result line per requested declaration.
            results: dict[str, list[str]] = defaultdict(list)
            unparsed: list[str] = []
            depends_re = re.compile(r"^'(.*)' depends on axioms: \[(.*)\]$")
            no_axioms_re = re.compile(r"^'(.*)' does not depend on any axioms$")
            for raw_line in audit_output.splitlines():
                line = raw_line.strip().lstrip("\ufeff")
                if not line:
                    continue
                match = depends_re.fullmatch(line)
                if match:
                    signature = ", ".join(
                        part.strip() for part in match.group(2).split(",") if part.strip()
                    )
                    results[match.group(1)].append(signature)
                    continue
                match = no_axioms_re.fullmatch(line)
                if match:
                    results[match.group(1)].append("")
                    continue
                unparsed.append(line)

            expected_set = set(declarations)
            missing = [name for name in declarations if name not in results]
            duplicates = [name for name, values in results.items() if len(values) != 1]
            unexpected = sorted(set(results) - expected_set)
            disallowed = [
                (name, values[0])
                for name, values in results.items()
                if len(values) == 1 and values[0] not in ALLOWED_AXIOM_SIGNATURES
            ]
            passed = sum(
                1
                for name in declarations
                if len(results.get(name, [])) == 1
                and results[name][0] in ALLOWED_AXIOM_SIGNATURES
            )
            signature_counts = Counter(
                values[0] for values in results.values() if len(values) == 1
            )
            emit(
                "Axiom result summary: passed={}/{} missing={} duplicates={} "
                "unexpected_declarations={} disallowed_axioms={} unparsed_lines={}".format(
                    passed,
                    len(declarations),
                    len(missing),
                    len(duplicates),
                    len(unexpected),
                    len(disallowed),
                    len(unparsed),
                )
            )
            for signature, count in sorted(signature_counts.items()):
                label = signature if signature else "<no axioms>"
                emit(f"  [{label}]: {count}")
            if missing:
                emit("Missing audit results: " + ", ".join(missing[:20]))
            if duplicates:
                emit("Duplicate audit results: " + ", ".join(duplicates[:20]))
            if unexpected:
                emit("Unexpected audit results: " + ", ".join(unexpected[:20]))
            if disallowed:
                emit("Disallowed axiom dependencies: " + repr(disallowed[:20]))
            if unparsed:
                emit("Unparsed Audit.log lines: " + repr(unparsed[:20]))

        elapsed_total = time.perf_counter() - started
        failures: list[str] = []
        if len(files) != EXPECTED_MODULES:
            failures.append(f"module count {len(files)} != {EXPECTED_MODULES}")
        if token_hits:
            failures.append(f"forbidden token hits: {token_hits}")
        if directive_hits:
            failures.append(
                f"line-start #check/#eval/#print directives: {directive_hits} "
                f"in {len(directive_modules)} modules"
            )
        if returncode_failures:
            failures.append("nonzero compiler return codes: " + ", ".join(returncode_failures))
        if warning_total:
            failures.append(f"compiler warnings: {warning_total} (required 0)")
        if nonempty_output:
            failures.append(
                f"modules with non-empty compiler output: {len(nonempty_output)} "
                f"(required 0): " + ", ".join(nonempty_output)
            )
        if len(declarations) != EXPECTED_THEOREMS:
            failures.append(f"theorem count {len(declarations)} != {EXPECTED_THEOREMS}")
        if audit_rc != 0:
            failures.append(f"Audit.lean return code {audit_rc}")
        if audit_warnings:
            failures.append(f"Audit.lean warnings: {audit_warnings}")
        if passed != EXPECTED_THEOREMS:
            failures.append(f"axiom checks passed: {passed}/{EXPECTED_THEOREMS}")
        if missing or duplicates or unexpected or disallowed or unparsed:
            failures.append(
                "axiom result integrity failure: "
                f"missing={len(missing)} duplicates={len(duplicates)} "
                f"unexpected={len(unexpected)} disallowed={len(disallowed)} "
                f"unparsed={len(unparsed)}"
            )
        if audit_output.count("error:") or audit_rc != 0:
            failures.append("Audit.log contains Lean errors")

        emit("")
        emit("=== RELEASE AUDIT SUMMARY ===")
        emit(f"Lean: {version_line}")
        emit(f"Modules scanned: {len(files)}/{EXPECTED_MODULES}")
        emit(f"Static forbidden-token hits: {token_hits}")
        emit(
            f"Static line-start #check/#eval/#print hits: {directive_hits} "
            f"in {len(directive_modules)} modules"
        )
        emit(
            f"Compiled with return code 0: "
            f"{len(build_order) - len(returncode_failures)}/{EXPECTED_MODULES}"
        )
        emit(f"Compiler warning total: {warning_total}")
        emit(f"Modules with non-empty compiler output: {len(nonempty_output)}")
        emit(f"Public theorems queried: {len(declarations)}/{EXPECTED_THEOREMS}")
        emit(f"Axiom checks passed: {passed}/{EXPECTED_THEOREMS}")
        emit(f"Total elapsed: {elapsed_total:.3f} s")
        if failures:
            emit("RESULT: FAIL")
            for failure in failures:
                emit("  - " + failure)
            return 1
        emit(f"RESULT: PASS ({EXPECTED_MODULES}/{EXPECTED_MODULES} clean modules, 0 warnings, {EXPECTED_THEOREMS}/{EXPECTED_THEOREMS} axiom checks)")
        return 0
    finally:
        log_handle.close()


if __name__ == "__main__":
    sys.exit(main())
