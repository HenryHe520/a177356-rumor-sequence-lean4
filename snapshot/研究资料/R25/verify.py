"""Run in R25 with Lean 4.33.1 on PATH. No change to release_bundle."""
from pathlib import Path
import subprocess
import os
import tempfile
import json
import sys

base = Path(__file__).resolve().parent
core = base.parents[1]/"release_bundle"/"lean"
env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.33.1")
def run(cmd, cwd):
    p = subprocess.run(cmd, cwd=cwd, env=env, text=True, encoding="utf-8",
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(p.stdout, end="", flush=True)
    p.check_returncode()
    return p.stdout

with tempfile.TemporaryDirectory() as tmp:
    env["LEAN_PATH"] = tmp
    run(["lean","--version"],base)
    for f, directory in (("H1Core",core),("H1Pivot",base)):
        log=run(["lean","-j","2","-o",str(Path(tmp)/(f+".olean")), f+".lean"],directory)
        if "sorryAx" in log or "warning:" in log:
            raise ValueError("Review compiler diagnostics")
    if log.count("depends on axioms: [propext, Classical.choice, Quot.sound]")!=8:
        raise ValueError("Unexpected audit output")
if "--lean-only" not in sys.argv:
    actual = json.loads(run([sys.executable,"pivot_sieve.py","--limit","2500"],base))
    if actual != json.loads((base/"pivot_results.json").read_text(encoding="utf-8-sig")):
        raise ValueError("Comparison failed")
print("PASS")
