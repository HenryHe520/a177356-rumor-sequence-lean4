#!/usr/bin/env python3
"""Round-14 pure-standard-library experiment backlog for A177356 H1.

Modules:
  1. q=25, u=21, r=19/23 continuation to total step 10^7.
  2. E1 full scan of three long orbits, plus the unified dyadic bound
     on those orbits, H1Sharp (a=1..10), and the improved z0=p+1 family.
  3. Exact Fraction verification of the T=42 non-periodic pair (Theorem 7).
  4. M_s decay table for u=500,1000 and Z+0, Z+1/3.

All computations are finite numerical checks; no Lean module is compiled or
modified by this script.
"""
from __future__ import annotations

import csv
import heapq
import json
import math
import platform
import sys
import time
from collections import deque
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent

LONG = [(155942, 2), (29752, 27770), (14686, 263)]
B_ODD = (1, 3, 5, 7, 9, 11, 15)


class Logger:
    def __init__(self) -> None:
        self.lines: list[str] = []

    def log(self, *parts: object) -> None:
        text = " ".join(str(p) for p in parts)
        print(text, flush=True)
        self.lines.append(text)

    def save(self, path: Path) -> None:
        path.write_text("\n".join(self.lines) + "\n", encoding="utf-8")


def offer_top(top: list, rank: tuple, rec: dict, k: int = 10) -> None:
    """Keep the k records with the smallest rank, sorted by rank."""
    if len(top) < k:
        top.append((rank, rec))
        top.sort(key=lambda z: z[0])
    elif rank < top[-1][0]:
        top[-1] = (rank, rec)
        top.sort(key=lambda z: z[0])


# ---------------------------------------------------------------------------
# Module 1: q=25, u=21, r=19 and r=23
# ---------------------------------------------------------------------------


def tail_structure(bits: list[int]) -> dict:
    s = "".join("1" if b else "0" for b in bits)
    n = len(s)
    periods: list[int] = []
    for d in range(1, min(100, n) + 1):
        if all(s[i] == s[i + d] for i in range(n - d)):
            periods.append(d)
    minimal_period = periods[0] if periods else None
    rots = ["0011", "0110", "1100", "1001"]
    exact_rotations = [r for r in rots if n % 4 == 0 and s == r * (n // 4)]
    suffix_0011 = 0
    pos = n
    while pos >= 4 and s[pos - 4 : pos] == "0011":
        suffix_0011 += 4
        pos -= 4
    suffix_any_rotation = 0
    for r in rots:
        cnt = 0
        pos = n
        while pos >= 4 and s[pos - 4 : pos] == r:
            cnt += 4
            pos -= 4
        suffix_any_rotation = max(suffix_any_rotation, cnt)
    return {
        "length": n,
        "bits": s,
        "minimal_finite_period_le_100": minimal_period,
        "periods_le_100": periods,
        "exact_repeat_of_0011": bool(n % 4 == 0 and s == "0011" * (n // 4)),
        "exact_period4_rotations": exact_rotations,
        "longest_suffix_repeat_of_0011_bits": suffix_0011,
        "longest_suffix_period4_rotation_bits": suffix_any_rotation,
        "last_16_bits": s[-16:],
    }


def q25_module(logger: Logger, cap: int = 10_000_000, block: int = 1000) -> dict:
    q, u = 25, 21
    rows: list[dict] = []
    for r in (19, 23):
        t0 = time.perf_counter()
        S = {r + q * k for k in range(u)}
        reduction_step = 0
        while len(S) > 2:
            reduction_step += 1
            mod = q * (u + reduction_step)
            S = {(2 * w) % mod for w in S}
        if len(S) != 2:
            raise AssertionError((r, reduction_step, len(S), sorted(S)))
        w1, w2 = sorted(S)
        checkpoints = [(reduction_step, w1, w2)]
        j = reduction_step
        merged = False
        merge_step = None
        merge_state = None

        # Fast two-integer continuation.  Checkpoints only save at block ends;
        # the last 200 bits are reconstructed from the last checkpoint.
        while j < cap and w1 != w2:
            stop = min(j + block, cap)
            hit = False
            for jj in range(j + 1, stop + 1):
                mod = q * (u + jj)
                y1 = w1 + w1
                w1 = y1 - mod if y1 >= mod else y1
                y2 = w2 + w2
                w2 = y2 - mod if y2 >= mod else y2
                if w1 == w2:
                    merged = True
                    merge_step = jj
                    merge_state = w1
                    j = jj
                    hit = True
                    break
            if hit:
                break
            j = stop
            checkpoints.append((j, w1, w2))

        row = {
            "q": q,
            "u": u,
            "r": r,
            "cap": cap,
            "reduction_step_to_two": reduction_step,
            "reduction_states": [w1 if j == reduction_step else checkpoints[0][1],
                                 w2 if j == reduction_step else checkpoints[0][2]],
            "merged": merged,
            "merge_step": merge_step,
            "merge_state": merge_state,
            "cap_reached_without_merge": bool(not merged and j == cap),
            "final_step": j,
            "final_states": [w1, w2],
        }
        # Restore the true reduction pair for the record (w1,w2 may have moved).
        row["reduction_states"] = [checkpoints[0][1], checkpoints[0][2]]

        if not merged:
            row["states_differ"] = w1 != w2
            row["difference_divisible_by_q"] = (w2 - w1) % q == 0
            row["difference_over_q_signed"] = (w2 - w1) // q
            row["difference_over_q_abs"] = abs(w2 - w1) // q
            target = cap - 200
            ck = max((c for c in checkpoints if c[0] <= target), key=lambda z: z[0])
            cj, a1, a2 = ck
            bits1: deque[int] = deque()
            bits2: deque[int] = deque()
            for jj in range(cj + 1, cap + 1):
                mod = q * (u + jj)
                y1 = a1 + a1
                b1 = 1 if y1 >= mod else 0
                a1 = y1 - mod if b1 else y1
                y2 = a2 + a2
                b2 = 1 if y2 >= mod else 0
                a2 = y2 - mod if b2 else y2
                bits1.append(b1)
                bits2.append(b2)
            if (a1, a2) != (w1, w2):
                raise AssertionError("checkpoint replay differs from final pair")
            if len(bits1) != 200 or len(bits2) != 200:
                raise AssertionError(("bad tail length", len(bits1), len(bits2)))
            tail1 = tail_structure(list(bits1))
            tail2 = tail_structure(list(bits2))
            row["last_200_bits"] = {"track1": tail1["bits"], "track2": tail2["bits"]}
            row["tail_analysis"] = {"track1": tail1, "track2": tail2}
            row["post_merge_next_bits"] = None
            row["post_merge_tail_analysis"] = None
        else:
            post_bits: list[int] = []
            post_state = merge_state
            post_n = min(200, cap - merge_step)
            for jj in range(merge_step + 1, merge_step + post_n + 1):
                mod = q * (u + jj)
                y = post_state + post_state
                b = 1 if y >= mod else 0
                post_state = y - mod if b else y
                post_bits.append(b)
            post_tail = tail_structure(post_bits)
            row["last_200_bits"] = None
            row["tail_analysis"] = None
            row["post_merge_next_bits"] = post_tail["bits"]
            row["post_merge_tail_analysis"] = post_tail

        row["elapsed_seconds"] = round(time.perf_counter() - t0, 3)
        rows.append(row)
        logger.log(
            f"[M1] r={r}: reduction_step={reduction_step} states={row['reduction_states']} "
            f"merged={merged} merge_step={merge_step} final_step={j} elapsed={row['elapsed_seconds']}s"
        )
        if not merged:
            logger.log(
                f"[M1] r={r}: final states={row['final_states']} "
                f"(w2-w1)/25={row['difference_over_q_signed']}"
            )
            for name in ("track1", "track2"):
                ta = row["tail_analysis"][name]
                logger.log(
                    f"[M1] r={r} {name}: exact0011={ta['exact_repeat_of_0011']} "
                    f"period4_rot={ta['exact_period4_rotations']} "
                    f"minimal_period={ta['minimal_finite_period_le_100']} "
                    f"suffix0011_bits={ta['longest_suffix_repeat_of_0011_bits']}"
                )
        else:
            ta = row["post_merge_tail_analysis"]
            logger.log(
                f"[M1] r={r}: post-merge next {ta['length']} bits: "
                f"exact0011={ta['exact_repeat_of_0011']} "
                f"period4_rot={ta['exact_period4_rotations']} "
                f"minimal_period={ta['minimal_finite_period_le_100']}"
            )
    return {"q": q, "u": u, "cap_total_step": cap, "rows": rows}


# ---------------------------------------------------------------------------
# Module 2: E1 full scan and unified dyadic bound
# ---------------------------------------------------------------------------

TABLE_01 = bytes([48 if i == 0 else (49 if i == 1 else i) for i in range(256)])


def trajectory(t: int, x: int, cap: int) -> tuple[bytearray, list[int], str]:
    assert 1 <= x <= t
    bits = bytearray()
    states = [x]
    cur = x
    for j in range(1, cap + 1):
        q, cur = divmod(2 * cur, t + j)
        if q not in (0, 1):
            raise AssertionError((t, x, j, q))
        bits.append(q)
        states.append(cur)
        if cur == 0:
            return bits, states, "zero"
    return bits, states, "capped"


def bits_to_int_lsb(bits: bytearray) -> int:
    s = bytes(bits).translate(TABLE_01)
    return int(s[::-1], 2)


def iter_set_positions(x: int, nbits: int) -> list[int]:
    if x == 0:
        return []
    data = x.to_bytes((nbits + 7) // 8, "little")
    out: list[int] = []
    for bi, val in enumerate(data):
        v = val
        base = bi * 8
        while v:
            lsb = v & -v
            out.append(base + lsb.bit_length() - 1)
            v ^= lsb
    return out


def erode_ones(mask: int, q: int) -> int:
    """Bit i is 1 iff q consecutive bits of mask starting at i are all 1."""
    r = mask
    for _ in range(q - 1):
        r &= r >> 1
        if r == 0:
            return 0
    return r


def theorem4_ps(t_stop: int) -> list[int]:
    ps = set(range(1, 65))
    for b in B_ODD:
        a = 0
        while True:
            p = (1 << a) * b
            if p >= t_stop:
                break
            ps.add(p)
            a += 1
    return sorted(p for p in ps if p < t_stop)


def unified_record(u: int, p: int, L: int) -> dict:
    h0 = (u + p + L - 1).bit_length()
    h1 = (u + L - 1).bit_length()
    bound = h0 + min(p, h1) - 1
    slack = bound - L
    return {
        "h0": h0,
        "h1": h1,
        "min_p_h1": min(p, h1),
        "bound": bound,
        "slack": slack,
        "ok": L <= bound,
    }


def scan_long_trajectory(
    T0: int,
    X0: int,
    ps: list[int],
    top_theorem4: list,
    delta1_witnesses: list,
    top_unified_long: list,
) -> dict:
    bits, states, status = trajectory(T0, X0, 500_000)
    if status != "zero":
        raise AssertionError((T0, X0, status))
    n = len(bits)
    B = bits_to_int_lsb(bits)
    stats = {
        "start": [T0, X0],
        "status": status,
        "bits_to_zero": n,
        "total_segments": 0,
        "segments_with_L_gt_p": 0,
        "theorem4_bound_violations": 0,
        "power_bound_violations": 0,
        "delta0_zero_violations": 0,
        "delta0_abs1_count": 0,
        "dyadic_segments_total": 0,
        "dyadic_segments_L_ge_8_scanned": 0,
        "unified_violations_L_ge_8": 0,
        "max_L_gt_p": 0,
        "p_scanned": 0,
    }
    for p in ps:
        width = n - p
        if width <= 0:
            continue
        stats["p_scanned"] += 1
        mask = (~(B ^ (B >> p))) & ((1 << width) - 1)
        startmask = mask & ~(mask << 1)
        seg_count = startmask.bit_count()
        stats["total_segments"] += seg_count
        is_dyadic = p & (p - 1) == 0
        if is_dyadic:
            stats["dyadic_segments_total"] += seg_count

        # Runs with length > p are exactly runs of at least p+1 ones.
        if p < 64:
            rlong = erode_ones(mask, p + 1)
            qcur = p + 1
        else:
            qcur = 65
            rlong = erode_ones(mask, qcur)
            while rlong and qcur < p + 1:
                rlong &= rlong >> 1
                qcur += 1
        if rlong:
            cand = startmask & rlong
            long_count = cand.bit_count()
            stats["segments_with_L_gt_p"] += long_count
            for i in iter_set_positions(cand, width):
                L = p + 1
                while i + L < width and bits[i + L] == bits[i + p + L]:
                    L += 1
                u = T0 + i
                h1 = (u + L - 1).bit_length()
                bound = p + h1
                slack = bound - L
                delta0 = states[i + 2 * p] - 2 * states[i + p] + states[i]
                if L > bound:
                    stats["theorem4_bound_violations"] += 1
                if (1 << (L - p - 1)) > u + L - 1:
                    stats["power_bound_violations"] += 1
                if delta0 == 0:
                    stats["delta0_zero_violations"] += 1
                if abs(delta0) == 1:
                    stats["delta0_abs1_count"] += 1
                    if len(delta1_witnesses) < 20:
                        delta1_witnesses.append(
                            {
                                "start": [T0, X0],
                                "u": u,
                                "p": p,
                                "i": i,
                                "L": L,
                                "delta0": delta0,
                                "z_i": states[i],
                                "z_ip": states[i + p],
                                "z_i2p": states[i + 2 * p],
                                "word": "".join("1" if b else "0" for b in bits[i : i + L]),
                            }
                        )
                stats["max_L_gt_p"] = max(stats["max_L_gt_p"], L)
                rec = {
                    "start": [T0, X0],
                    "u": u,
                    "i": i,
                    "p": p,
                    "L": L,
                    "h1": h1,
                    "bound": bound,
                    "slack": slack,
                    "delta0": delta0,
                    "delta0_abs": abs(delta0),
                    "power_ok": (1 << (L - p - 1)) <= u + L - 1,
                    "states": [states[i], states[i + p], states[i + 2 * p]],
                    "word": "".join("1" if b else "0" for b in bits[i : i + L]),
                }
                rank = (slack, -L, u, p, i, T0, X0)
                offer_top(top_theorem4, rank, rec, 10)

        # Unified dyadic bound: check every run with L >= 8.  Runs with L <= 7
        # have slack >= 7 because u >= 14686 forces h0,h1 >= 14 and min(p,h1)>=1.
        if is_dyadic and seg_count:
            ru = erode_ones(mask, 8)
            if ru:
                candu = startmask & ru
                for i in iter_set_positions(candu, width):
                    L = 8
                    while i + L < width and bits[i + L] == bits[i + p + L]:
                        L += 1
                    stats["dyadic_segments_L_ge_8_scanned"] += 1
                    u = T0 + i
                    urec = unified_record(u, p, L)
                    rec = {
                        "start": [T0, X0],
                        "u": u,
                        "i": i,
                        "p": p,
                        "L": L,
                        **urec,
                    }
                    if not urec["ok"]:
                        stats["unified_violations_L_ge_8"] += 1
                    rank = (urec["slack"], -L, u, p, i, T0, X0)
                    offer_top(top_unified_long, rank, rec, 10)
    return stats


def construction_family(family: str, a: int) -> tuple[int, int, int]:
    p = 1 << a
    if family == "H1Sharp":
        u = (1 << p) * (2 * p) - 3 * p
        x = 2 * p
    elif family == "improved":
        u = (1 << p) * (p + 1) - 2 * p - 1
        x = p + 1
    else:
        raise ValueError(family)
    return p, u, x


def scan_constructions(logger: Logger) -> dict:
    out: dict = {}
    global_min_records: list[dict] = []
    for family in ("H1Sharp", "improved"):
        rows = []
        prefix_checks = 0
        prefix_violations_all = 0
        prefix_violations_proper = 0
        max_violations = 0
        for a in range(1, 11):
            p, u, x = construction_family(family, a)
            bits, states, status = trajectory(u, x, 3 * p)
            if len(bits) != 3 * p:
                raise AssertionError((family, a, len(bits), status))
            L = 0
            limit = len(bits) - p
            while L < limit and bits[L] == bits[L + p]:
                L += 1
            if L != 2 * p - 1:
                raise AssertionError((family, a, p, L, 2 * p - 1))
            maxrec = unified_record(u, p, L)
            if not maxrec["ok"]:
                max_violations += 1
            max_record = {
                "family": family,
                "a": a,
                "p": p,
                "u": u,
                "x": x,
                "L": L,
                "status": status,
                **maxrec,
            }
            global_min_records.append(max_record)
            pref_min = None
            for ell in range(1, L + 1):
                erec = unified_record(u, p, ell)
                prefix_checks += 1
                if not erec["ok"]:
                    prefix_violations_all += 1
                    if ell < L:
                        prefix_violations_proper += 1
                rank = (erec["slack"], -ell, a, u, p)
                if pref_min is None or rank < pref_min[0]:
                    pref_min = (
                        rank,
                        {
                            "family": family,
                            "a": a,
                            "p": p,
                            "u": u,
                            "l": ell,
                            "L_max": L,
                            **erec,
                        },
                    )
            global_min_records.append(pref_min[1])
            rows.append(
                {
                    "a": a,
                    "p": p,
                    "u": u,
                    "x": x,
                    "L": L,
                    "maximal": max_record,
                    "prefix_min_slack_witness": pref_min[1],
                }
            )
            logger.log(
                f"[M2] {family} a={a} p={p} L={L} h0={maxrec['h0']} h1={maxrec['h1']} "
                f"max_slack={maxrec['slack']} prefix_min_slack={pref_min[1]['slack']} "
                f"prefix_min_l={pref_min[1]['l']}"
            )
        family_rows = [r for r in rows]
        min_record = min(
            (
                rec
                for r in family_rows
                for rec in (r["maximal"], r["prefix_min_slack_witness"])
            ),
            key=lambda rec: (rec["slack"], -(rec.get("L", rec.get("l", 0))), rec["a"]),
        )
        out[family] = {
            "a_range": [1, 10],
            "maximal_checks": 10,
            "maximal_violations": max_violations,
            "maximal_prefix_match_L_equals_2p_minus_1": True,
            "prefix_checks_l_1_to_L": prefix_checks,
            "prefix_violations_all_l": prefix_violations_all,
            "prefix_violations_proper_l_lt_L": prefix_violations_proper,
            "min_slack_witness": min_record,
            "rows": rows,
        }
    global_min = min(
        global_min_records,
        key=lambda rec: (rec["slack"], -(rec.get("L", rec.get("l", 0))), rec.get("family", "")),
    )
    out["global_min_slack_witness"] = global_min
    out["global_maximal_and_prefix_violation_count"] = sum(
        out[f]["maximal_violations"] + out[f]["prefix_violations_proper_l_lt_L"]
        for f in ("H1Sharp", "improved")
    )
    return out


def e1_module(logger: Logger) -> tuple[dict, list[dict], list[dict], list[dict]]:
    top_theorem4: list = []
    top_unified_long: list = []
    delta1_witnesses: list[dict] = []
    out: dict = {"long": {}, "constructions": {}}
    for T0, X0 in LONG:
        t0 = time.perf_counter()
        ps = theorem4_ps(500_000)
        stats = scan_long_trajectory(
            T0, X0, ps, top_theorem4, delta1_witnesses, top_unified_long
        )
        stats["p_count"] = stats["p_scanned"]
        stats["p_min"] = min(ps)
        stats["p_max"] = max(ps)
        stats["elapsed_seconds"] = round(time.perf_counter() - t0, 3)
        out["long"][f"{T0},{X0}"] = stats
        logger.log(
            f"[M2] long ({T0},{X0}) bits={stats['bits_to_zero']} p_count={stats['p_count']} "
            f"segments={stats['total_segments']} L>p={stats['segments_with_L_gt_p']} "
            f"viol(T4/power/delta)={stats['theorem4_bound_violations']}/"
            f"{stats['power_bound_violations']}/{stats['delta0_zero_violations']} "
            f"abs_delta0=1:{stats['delta0_abs1_count']} dyadic_total={stats['dyadic_segments_total']} "
            f"unified(L>=8)_viol={stats['unified_violations_L_ge_8']} "
            f"elapsed={stats['elapsed_seconds']}s"
        )
    out["theorem4_totals"] = {
        "total_segments": sum(z["total_segments"] for z in out["long"].values()),
        "segments_with_L_gt_p": sum(z["segments_with_L_gt_p"] for z in out["long"].values()),
        "bound_violations": sum(z["theorem4_bound_violations"] for z in out["long"].values()),
        "power_bound_violations": sum(z["power_bound_violations"] for z in out["long"].values()),
        "delta0_zero_violations": sum(z["delta0_zero_violations"] for z in out["long"].values()),
        "delta0_abs1_count": sum(z["delta0_abs1_count"] for z in out["long"].values()),
        "delta0_abs1_witnesses_recorded": len(delta1_witnesses),
    }
    top_list = [rec for _, rec in top_theorem4]
    out["theorem4_min_slack_top10"] = top_list
    out["delta0_abs1_witnesses"] = delta1_witnesses
    if top_list:
        out["theorem4_worst_top10_slack"] = top_list[-1]["slack"]
        out["theorem4_short_L_le_p_slack_lower_bound"] = 14
        out["theorem4_top10_includes_all_possible_minimizers"] = (
            top_list[-1]["slack"] < 14
        )
        logger.log(
            "[M2] theorem4 top min-slack:",
            json.dumps(top_list[:3], ensure_ascii=False),
        )
        logger.log(
            "[M2] theorem4 top10 worst slack=",
            top_list[-1]["slack"],
        )
        if out["theorem4_totals"]["delta0_abs1_count"]:
            logger.log(
                "[M2] delta0 abs1 first witness:",
                json.dumps(delta1_witnesses[0], ensure_ascii=False),
            )

    constructions = scan_constructions(logger)
    out["constructions"] = constructions
    long_unified = [rec for _, rec in top_unified_long]
    out["unified_long_dyadic"] = {
        "total_dyadic_segments": sum(z["dyadic_segments_total"] for z in out["long"].values()),
        "segments_L_ge_8_scanned": sum(
            z["dyadic_segments_L_ge_8_scanned"] for z in out["long"].values()
        ),
        "violations_L_ge_8": sum(z["unified_violations_L_ge_8"] for z in out["long"].values()),
        "excluded_L_le_7_slack_lower_bound": 7,
        "excluded_L_le_7_violation_count": 0,
        "min_slack_top10": long_unified,
        "top10_worst_slack": long_unified[-1]["slack"] if long_unified else None,
        "top10_includes_all_possible_minimizers": (
            bool(long_unified) and long_unified[-1]["slack"] < 7
        ),
    }
    out["unified_dyadic_violations_total"] = (
        out["unified_long_dyadic"]["violations_L_ge_8"]
        + constructions["global_maximal_and_prefix_violation_count"]
    )
    out["unified_dyadic_all_slack_min_witness"] = min(
        [long_unified[0], constructions["global_min_slack_witness"]],
        key=lambda rec: (rec["slack"], -rec.get("L", rec.get("l", 0))),
    )
    logger.log(
        "[M2] unified long min slack witness:",
        json.dumps(long_unified[0], ensure_ascii=False),
    )
    logger.log(
        "[M2] unified constructions/global min slack witness:",
        json.dumps(constructions["global_min_slack_witness"], ensure_ascii=False),
    )
    logger.log(
        "[M2] unified total violations (long + H1Sharp + improved) =",
        out["unified_dyadic_violations_total"],
    )
    return out, top_list, delta1_witnesses, long_unified


# ---------------------------------------------------------------------------
# Module 3: Theorem 7 exact Fraction check at T=42
# ---------------------------------------------------------------------------


def frac_step(z: Fraction, mod: int) -> tuple[int, Fraction]:
    y = z * 2
    bit = y.numerator // (y.denominator * mod)
    if bit not in (0, 1):
        raise AssertionError(("unexpected quotient bit", bit, z, mod))
    rem = y - bit * mod
    if not (0 <= rem < mod):
        raise AssertionError(("bad remainder", rem, mod))
    return bit, rem


def theorem7_module(logger: Logger) -> dict:
    T = 42
    k = T // 3
    free_m = {1, 2, 4, 8, 16, 32}
    base0 = Fraction(4, 21) * T + Fraction(32, 49)
    basep = Fraction(11, 21) * T + Fraction(32, 49)
    extra0 = sum(
        (Fraction(T + 6 * m + 2, 1 << (6 * m + 2)) for m in sorted(free_m)),
        Fraction(0),
    )
    z0 = base0 + extra0
    zp0 = basep + extra0
    if zp0 - z0 != 14:
        raise AssertionError(("z0 difference not 14", zp0 - z0))

    def expected_block(m: int) -> tuple[list[int], list[int]]:
        a = 1 if m in free_m else 0
        return [0, a, 1, 1, 0, 0], [1, a, 0, 0, 0, 1]

    blocks = 40
    q_all: list[int] = []
    qp_all: list[int] = []
    for m in range(blocks):
        qb, qpb = expected_block(m)
        q_all.extend(qb)
        qp_all.extend(qpb)

    steps = 210
    z = z0
    zp = zp0
    zs = [z]
    zps = [zp]
    q_actual: list[int] = []
    qp_actual: list[int] = []
    for j in range(1, steps + 1):
        mod = T + j
        b, z = frac_step(z, mod)
        bp, zp = frac_step(zp, mod)
        q_actual.append(b)
        qp_actual.append(bp)
        zs.append(z)
        zps.append(zp)

    qmatch = sum(a == b for a, b in zip(q_actual, q_all[:steps]))
    qpmatch = sum(a == b for a, b in zip(qp_actual, qp_all[:steps]))
    bounds_ok = all(0 < zs[j] < T + j for j in range(steps + 1)) and all(
        0 < zps[j] < T + j for j in range(steps + 1)
    )
    diff_checks = []
    max_error = Fraction(0)
    for m in range(36):
        j = 6 * m
        diff = zps[j] - zs[j]
        err = diff - (14 + 2 * m)
        if abs(err) > max_error:
            max_error = abs(err)
        diff_checks.append(
            {
                "m": m,
                "step": j,
                "z_minus_z": str(diff),
                "expected": 14 + 2 * m,
                "error": str(err),
                "exact_zero_error": err == 0,
            }
        )
    if max_error != 0:
        raise AssertionError(("multiples-of-six difference error", max_error))
    a_positions = [6 * m + 2 for m in sorted(free_m)]
    free_positions = [6 * m + 2 for m in range(36)]
    other_free_positions = sorted(set(free_positions) - set(a_positions))
    a_bits_ok = all(q_all[j - 1] == 1 and qp_all[j - 1] == 1 for j in a_positions)
    other_free_zero = all(
        q_all[j - 1] == 0 and qp_all[j - 1] == 0 for j in other_free_positions
    )

    # Independent partial-sum cross-check of the 240-bit truncation.
    partial0 = sum(
        (Fraction((T + j) * q_all[j - 1], 1 << j) for j in range(1, 241)),
        Fraction(0),
    )
    partialp = sum(
        (Fraction((T + j) * qp_all[j - 1], 1 << j) for j in range(1, 241)),
        Fraction(0),
    )
    trunc_err0 = abs(z0 - partial0)
    trunc_errp = abs(zp0 - partialp)
    trunc_ok = trunc_err0 < Fraction(1, 1 << 220) and trunc_errp < Fraction(1, 1 << 220)

    out = {
        "T": T,
        "k": k,
        "free_a_indices": sorted(free_m),
        "b_all_zero": True,
        "steps": steps,
        "blocks_expected": blocks,
        "z0_fraction": str(z0),
        "zprime0_fraction": str(zp0),
        "z0_numerator": z0.numerator,
        "z0_denominator": z0.denominator,
        "zprime0_numerator": zp0.numerator,
        "zprime0_denominator": zp0.denominator,
        "zprime0_minus_z0_exact": str(zp0 - z0),
        "difference_equals_14_exact": zp0 - z0 == 14,
        "q_bits_match_count": qmatch,
        "qprime_bits_match_count": qpmatch,
        "all_210_bits_match": qmatch == steps and qpmatch == steps,
        "common_a_positions_1based": a_positions,
        "common_a_positions_all_one": a_bits_ok,
        "other_free_a_positions_count": len(other_free_positions),
        "other_free_a_positions_all_zero": other_free_zero,
        "all_states_strictly_inside_positive_range": bounds_ok,
        "states_checked_j_0_to": steps,
        "difference_multiple6_checks": diff_checks,
        "max_abs_difference_error": str(max_error),
        "all_multiple6_differences_zero_error": max_error == 0,
        "truncated_240_partial_crosscheck": {
            "abs_error_z0": str(trunc_err0),
            "abs_error_zprime0": str(trunc_errp),
            "both_less_than_2pow_minus220": trunc_ok,
            "note": "closed-form finite rational was used as exact z0,zprime0; partial sums are only a cross-check",
        },
        "actual_q_bits": "".join(map(str, q_actual)),
        "actual_qprime_bits": "".join(map(str, qp_actual)),
    }
    logger.log(
        f"[M3] T=42 z0={z0} z'0={zp0} diff={zp0-z0} "
        f"bits_match={qmatch}/{qpmatch} of {steps} bounds_ok={bounds_ok} "
        f"max_diff_error={max_error} trunc_err_ok={trunc_ok}"
    )
    logger.log(
        "[M3] common a=1 positions (1-based):",
        a_positions,
        "other free positions zero:",
        other_free_zero,
    )
    return out


# ---------------------------------------------------------------------------
# Module 4: M_s decay scale table
# ---------------------------------------------------------------------------


def ms_module(logger: Logger) -> dict:
    targets = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192]
    target_set = set(targets)
    out: dict = {}
    rows_out: list[dict] = []
    for u in (500, 1000):
        for q, name in ((1, "Z+0"), (3, "Z+1/3")):
            t0 = time.perf_counter()
            if q == 1:
                S = set(range(1, u + 1))
            else:
                S = {q * k + 1 for k in range(u)}
            rows = []
            for s in range(1, 8193):
                mod = q * (u + s)
                S = {(2 * w) % mod for w in S}
                if q == 1:
                    S.discard(0)
                if s in target_set:
                    heuristic = 4.0 / (math.log(1.0 + s / u) + 4.0 / u)
                    rec = {
                        "s": s,
                        "M_s": len(S),
                        "heuristic": heuristic,
                        "difference_M_minus_heuristic": len(S) - heuristic,
                    }
                    rows.append(rec)
                    rows_out.append({"u": u, "coset": name, **rec})
            key = f"u{u}_{name}"
            out[key] = {
                "u": u,
                "coset": name,
                "q": q,
                "steps_run": 8192,
                "rows": rows,
                "elapsed_seconds": round(time.perf_counter() - t0, 3),
            }
            logger.log(
                f"[M4] u={u} {name}: " + ", ".join(f"s={r['s']} M={r['M_s']} heur={r['heuristic']:.3f}" for r in rows)
            )
    return {"targets": targets, "rows": out, "flat_rows": rows_out}


def make_csv_rows(
    m1: dict,
    m2: dict,
    top4: list[dict],
    delta1: list[dict],
    long_unified: list[dict],
    m3: dict,
    m4: dict,
) -> list[dict]:
    rows: list[dict] = []

    def row(**kw: object) -> None:
        base = {
            "module": "",
            "kind": "",
            "start_t": "",
            "start_x": "",
            "r": "",
            "u": "",
            "p": "",
            "i": "",
            "L": "",
            "h0": "",
            "h1": "",
            "bound": "",
            "slack": "",
            "delta0": "",
            "step": "",
            "state1": "",
            "state2": "",
            "bit_position_1based": "",
            "s_value": "",
            "M_s": "",
            "heuristic": "",
            "note": "",
        }
        base.update(kw)
        rows.append(base)

    for rec in m1["rows"]:
        m1_note = (
            f"merged={rec['merged']};reduction_step={rec['reduction_step_to_two']};"
            f"ratio_diff={(rec.get('difference_over_q_signed',''))}"
        )
        if rec["merged"] and rec.get("post_merge_tail_analysis"):
            ta = rec["post_merge_tail_analysis"]
            m1_note += (
                f";post_merge_period4_rot={ta['exact_period4_rotations']};"
                f"post_merge_min_period={ta['minimal_finite_period_le_100']}"
            )
        row(
            module="M1",
            kind="q25_tail",
            r=rec["r"],
            u=rec["u"],
            step=rec["merge_step"] if rec["merged"] else rec["final_step"],
            state1=rec["final_states"][0],
            state2=rec["final_states"][1],
            note=m1_note,
        )
    for rec in top4:
        row(
            module="M2",
            kind="theorem4_min_slack",
            start_t=rec["start"][0],
            start_x=rec["start"][1],
            u=rec["u"],
            i=rec["i"],
            p=rec["p"],
            L=rec["L"],
            h1=rec["h1"],
            bound=rec["bound"],
            slack=rec["slack"],
            delta0=rec["delta0"],
            note=f"word={rec['word']}",
        )
    for rec in delta1:
        row(
            module="M2",
            kind="delta0_abs1",
            start_t=rec["start"][0],
            start_x=rec["start"][1],
            u=rec["u"],
            i=rec["i"],
            p=rec["p"],
            L=rec["L"],
            delta0=rec["delta0"],
            note=f"z_i={rec['z_i']};z_ip={rec['z_ip']};z_i2p={rec['z_i2p']};word={rec['word']}",
        )
    for rec in long_unified:
        row(
            module="M2",
            kind="unified_long_dyadic_min_slack",
            start_t=rec["start"][0],
            start_x=rec["start"][1],
            u=rec["u"],
            i=rec["i"],
            p=rec["p"],
            L=rec["L"],
            h0=rec["h0"],
            h1=rec["h1"],
            bound=rec["bound"],
            slack=rec["slack"],
            note="dyadic maximal segment",
        )
    for family in ("H1Sharp", "improved"):
        fam = m2["constructions"][family]
        for rr in fam["rows"]:
            rec = rr["maximal"]
            row(
                module="M2",
                kind=f"unified_{family}_maximal",
                u=rec["u"],
                p=rec["p"],
                L=rec["L"],
                h0=rec["h0"],
                h1=rec["h1"],
                bound=rec["bound"],
                slack=rec["slack"],
                note=f"a={rr['a']};ok={rec['ok']}",
            )
            pr = rr["prefix_min_slack_witness"]
            row(
                module="M2",
                kind=f"unified_{family}_prefix_min_slack",
                u=pr["u"],
                p=pr["p"],
                L=pr["l"],
                h0=pr["h0"],
                h1=pr["h1"],
                bound=pr["bound"],
                slack=pr["slack"],
                note=f"a={pr['a']};Lmax={pr['L_max']};ok={pr['ok']}",
            )
    for pos in m3["common_a_positions_1based"]:
        row(
            module="M3",
            kind="theorem7_common_a_bit_position",
            bit_position_1based=pos,
            note="q and qprime bit both equal 1 at this 6m+2 position",
        )
    row(
        module="M3",
        kind="theorem7_summary",
        note=(
            f"z0_diff={m3['zprime0_minus_z0_exact']};"
            f"bits={m3['q_bits_match_count']}/{m3['qprime_bits_match_count']};"
            f"bounds_ok={m3['all_states_strictly_inside_positive_range']};"
            f"diff_zero_error={m3['all_multiple6_differences_zero_error']}"
        ),
    )
    for rec in m4["flat_rows"]:
        row(
            module="M4",
            kind="Ms_decay",
            u=rec["u"],
            s_value=rec["s"],
            M_s=rec["M_s"],
            heuristic=round(rec["heuristic"], 6),
            note=rec["coset"],
        )
    return rows


def main() -> None:
    t0 = time.perf_counter()
    logger = Logger()
    logger.log("Round 14 experiments for A177356 H1")
    logger.log("Python:", sys.version.replace("\n", " "))
    logger.log("Platform:", platform.platform())
    logger.log("Scope: pure finite experiments; no Lean or old files modified.")

    m1 = q25_module(logger)
    m2, top4, delta1, long_unified = e1_module(logger)
    m3 = theorem7_module(logger)
    m4 = ms_module(logger)

    elapsed = time.perf_counter() - t0
    summary = {
        "meta": {
            "round": 14,
            "python": sys.version.split()[0],
            "platform": platform.platform(),
            "elapsed_seconds": round(elapsed, 3),
            "notes": [
                "finite numerical checks only",
                "no Lean compiled or changed",
                "q25 continuation cap is total step j<=10^7 counted from layer u=21",
                "Theorem 7 uses the exact closed-form finite rational seed allowed by the task",
            ],
        },
        "module1_q25_tail": m1,
        "module2_E1": m2,
        "module3_theorem7": m3,
        "module4_Ms": m4,
    }
    (ROOT / "round14_summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8"
    )
    rows = make_csv_rows(m1, m2, top4, delta1, long_unified, m3, m4)
    fields = [
        "module",
        "kind",
        "start_t",
        "start_x",
        "r",
        "u",
        "p",
        "i",
        "L",
        "h0",
        "h1",
        "bound",
        "slack",
        "delta0",
        "step",
        "state1",
        "state2",
        "bit_position_1based",
        "s_value",
        "M_s",
        "heuristic",
        "note",
    ]
    with open(ROOT / "round14_witnesses.csv", "w", newline="", encoding="utf-8") as f:
        wr = csv.DictWriter(f, fieldnames=fields)
        wr.writeheader()
        wr.writerows(rows)
    logger.log(f"Wrote round14_summary.json ({len(rows)} CSV witness rows)")
    logger.log(f"Total elapsed_seconds={elapsed:.3f}")
    logger.save(ROOT / "round14_experiments.log")
    print("ROUND14_OK")


if __name__ == "__main__":
    main()
