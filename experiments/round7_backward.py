#!/usr/bin/env python3
"""Round-7 corrected backward predecessor computation.

A state (t,x) can be reached by a forward step only when 0<x<t.  Its positive
predecessors at layer t-1 are y in [1,t-1] with 2*y mod t = x.  When t is even
only x even is possible; candidate enumeration checks x/2 and (x+t)/2.
"""
from __future__ import annotations
import json
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def preds(t, x):
    if not (0 < x < t) or t <= 1:
        return []
    cand = []
    if x % 2 == 0 and 1 <= x // 2 <= t - 1:
        cand.append(x // 2)
    if (x + t) % 2 == 0 and 1 <= (x + t) // 2 <= t - 1:
        cand.append((x + t) // 2)
    out = []
    for y in cand:
        if 2 * y % t == x and y not in out:
            out.append(y)
    return sorted(out)


def longest(t, x):
    # DAG by decreasing layer. Returns (max additional steps, set of all reachable states, chain from (t,x) backwards)
    memo = {}

    def rec(t, x):
        key = (t, x)
        if key in memo:
            return memo[key]
        ps = preds(t, x)
        if not ps:
            res = (0, {(t, x)}, [(t, x)])
        else:
            bestd = -1
            allstates = {(t, x)}
            bestchain = []
            for y in ps:
                d, st, ch = rec(t - 1, y)
                allstates |= st
                if 1 + d > bestd:
                    bestd = 1 + d
                    bestchain = [(t, x)] + ch
            res = (bestd, allstates, bestchain)
        memo[key] = res
        return res

    return rec(t, x)


def main():
    out = {"predicate": "0<x<t; y in [1,t-1], 2*y mod t=x", "naive_check_t_le_128": {}, "round6_regroups": {}}
    mismatches = 0
    checked = 0
    for t in range(1, 129):
        fwd = {x: [] for x in range(1, t + 1)}
        for y in range(1, t):
            x = (2 * y) % t
            if x >= 1:
                fwd[x].append(y)
        for x in range(1, t + 1):
            checked += 1
            if preds(t, x) != sorted(fwd[x]):
                mismatches += 1
                if mismatches < 10:
                    print("MISMATCH", t, x, preds(t, x), fwd[x])
    out["naive_check_t_le_128"] = {"states_checked": checked, "mismatches": mismatches}
    old = json.loads((ROOT / "round6_backward.json").read_text())
    diffs = []
    for bkey, arr in old.items():
        b = int(bkey.split("=")[1])
        for row in arr:
            a = row["a"]; p = (1 << a) * b
            u = (1 << p) * (2 * p) - 3 * p
            x = 2 * p
            d, states, chain = longest(u, x)
            oldd = row["max_backward_steps"]
            rec = {"a": a, "b": b, "p": p, "start": [u, x], "old_round6_depth": oldd,
                   "correct_depth": d, "difference_correct_minus_old": d - oldd,
                   "distinct_states_explored": len(states),
                   "longest_chain_layer_state": [list(z) for z in chain]}
            out["round6_regroups"][f"b={b},a={a}"] = rec
            diffs.append((b, a, oldd, d))
            print(f"b={b} a={a} p={p} old={oldd} corrected={d} states={len(states)} chain_head={chain[-1] if chain else None}")
    out["differences_summary"] = [{"b": b, "a": a, "old": o, "correct": n} for b, a, o, n in diffs]
    (ROOT / "round7_backward.json").write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")
    print("naive:", out["naive_check_t_le_128"], "mismatches", mismatches)


if __name__ == "__main__":
    main()
