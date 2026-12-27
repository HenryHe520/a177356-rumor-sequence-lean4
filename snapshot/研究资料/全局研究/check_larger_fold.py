"""Repeat a whole-layer synchronization test with optional stop at batch boundaries.
The two canonical continuations are read from an independently checked event log.
"""
import argparse
import check_fold_batches as fold
from route import here, compile_local

flag = here / "pause_replay.flag"


class Pausable:
    def __init__(self, dll):
        self.lib = dll

    def __getattr__(self, name):
        if flag.exists():
            raise InterruptedError("stopped at a batch boundary")
        return getattr(self.lib, name)


def main(t, cap):
    assert 4 <= t <= 1<<34 and t%2 == 0 and t+32 < cap <= 353617531484
    with compile_local("fold_batches",("-march=native",)) as dll:
        fold.config(dll)
        try:
            result = fold.run(Pausable(dll), t, cap, 30, 2_000_000)
        except InterruptedError:
            print("batch search stopped", flush=True)
            return
        if result is None:
            print("not synchronized before cap", flush=True)
            return
    s,d = result
    print("synchronized", t, s, d, flush=True)
    lines=(here / "verify_route.log").read_text(encoding="utf-8-sig").splitlines()
    assert lines[-1]=="OK"
    events=[(int(z[0]), z[1]) for line in lines if (z:=line.split()) and z[0].isdigit()]
    print("confirmed events after synchronization", [(m,e) for m,e in events if m>s+2],flush=True)
    print("OK",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--layer",type=int,default=1<<34)
    p.add_argument("--cap",type=int,default=129465909326)
    a=p.parse_args()
    main(a.layer,a.cap)
