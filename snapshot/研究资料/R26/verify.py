"""Rebuild the round 26 Lean sources from scratch and audit the printed theorems."""
import os
from pathlib import Path
import subprocess
import tempfile

here = Path(__file__).resolve().parent
core = here.parents[1] / "release_bundle" / "lean"
env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1")
with tempfile.TemporaryDirectory() as tmp:
    env["LEAN_PATH"] = tmp
    def check(cwd, *args):
        run = subprocess.run(["lean", *args], cwd=cwd, env=env, encoding="utf-8",
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(run.stdout, end="", flush=True)
        run.check_returncode()
        if any(s in run.stdout for s in ("warning:", "sorryAx", "error:")):
            raise RuntimeError("Compiler or audit issue")
        return run.stdout
    check(here, "--version")
    count = 0
    for module in ("H1Core","H1Joint","H1Periodic","H1SharpJoint","H1NoPivot","H1Barrier"):
        src = core if module == "H1Core" else here
        print("Checking", module, flush=True)
        output = check(src, "-j", "2", "-o", str(Path(tmp)/(module+".olean")),module+".lean")
        for line in output.splitlines():
            if "depends on axioms:" in line:
                names = set(line.split("[")[-1].rstrip("]").split(", "))
                if names - {"propext","Classical.choice","Quot.sound"}:
                    raise RuntimeError(line)
                count += 1
    if count != 19:
        raise RuntimeError(f"Expected 19 audit entries, got {count}")
    print("PASS", count)
