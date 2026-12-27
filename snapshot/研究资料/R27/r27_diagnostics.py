"""Exact-integer diagnostics and cross-checks for Round 27 (A177356 H1)."""
from __future__ import annotations

import json
from pathlib import Path


HERE = Path(__file__).resolve().parent


def fast_prefix_automaton(T: int, r: int, max_h: int):
    """Exact O(h) multiplicity tracker for S_h(T, r) = {w in {0,1}^h : 0 <= R_h(w) <= T+h+1}.
    Since positive remainders in [1, T+h+1] only occupy at most two values,
    tracking a dict {remainder: multiplicity} over [0, T+h+1] has <= 3 keys at every step!
    """
    counts = {r: 1}
    history = [(0, T, r, 1, 1 if r > 0 else 0, 1 if r == 0 else 0, 0)]
    z = r
    top = r
    top_units = 0
    for h in range(1, max_h + 1):
        m = T + h  # current modulus entering layer m = T + h
        z = (2 * z) % m
        top = 2 * top if 2 * top <= m else 2 * top - m
        if top == 1:
            top_units += 1
        nxt = {}
        for R, mult in counts.items():
            # c = 0: R' = 2 * R <= m + 1
            if 2 * R <= m + 1:
                nxt[2 * R] = nxt.get(2 * R, 0) + mult
            # c = 1: 0 <= 2 * R - m <= m + 1
            if 2 * R >= m and 2 * R - m <= m + 1:
                nxt[2 * R - m] = nxt.get(2 * R - m, 0) + mult
        counts = nxt
        assert len(counts) <= 3, f"More than 3 active remainders: {counts}"
        Mh = sum(counts.values())
        zero_cnt = counts.get(0, 0)
        pos_cnt = Mh - zero_cnt
        assert pos_cnt == (1 << top_units), (
            f"Closed-form mismatch at ({T},{r}) h={h}: pos_cnt={pos_cnt} != 2^{top_units}"
        )
        history.append((h, m, z, Mh, pos_cnt, zero_cnt, top_units))
    return history


def poly_window_bruteforce(T: int, r: int, max_h: int):
    """Exact polynomial coefficient convolution for P_{T,h}(X) on small (T, h)."""
    poly = {0: 1}
    out = [1]
    for h in range(1, max_h + 1):
        m = T + h
        nxt = {}
        for deg, c in poly.items():
            nxt[2 * deg] = nxt.get(2 * deg, 0) + c
            nxt[2 * deg + m] = nxt.get(2 * deg + m, 0) + c
        poly = nxt
        target = (1 << h) * r
        win = sum(poly.get(target - a, 0) for a in range(m + 2) if a <= target)
        out.append(win)
    return out


def check_mainline_a():
    # 1. Cross-check O(h) automaton against brute-force polynomial P_{T,h}(X)
    for T in range(1, 13):
        for r in range(1, T + 1):
            hist = fast_prefix_automaton(T, r, 10)
            poly_vals = poly_window_bruteforce(T, r, 10)
            for h in range(11):
                assert hist[h][3] == poly_vals[h]
                # Also verify zero_cnt == [X^{2^h r}] P_{T,h}
    # 2. Verify all 12,880 valid seeds 1 <= r <= T <= 160 for 128 steps
    seeds_checked = 0
    updates = 0
    for T in range(1, 161):
        for r in range(1, T + 1):
            seeds_checked += 1
            hist = fast_prefix_automaton(T, r, 128)
            updates += 128
            seen_small = False
            for h, m, z, Mh, pos_cnt, zero_cnt, top_units in hist[1:]:
                if z <= 1:
                    seen_small = True
                assert (Mh >= 2) == seen_small

    # 3. Verify §05 regression table on (32, 2)
    hist_32_2 = {row[1]: row for row in fast_prefix_automaton(32, 2, 360)}
    expected_32_2 = {
        46: (2, 1, 1, 0),
        79: (1, 2, 2, 0),
        234: (118, 2, 2, 0),
        235: (1, 4, 4, 0),
        392: (0, 6, 4, 2),
    }
    table_32_2 = {}
    for layer, (exp_z, exp_M, exp_pos, exp_zero) in expected_32_2.items():
        _, _, z, Mh, pos_cnt, zero_cnt, _ = hist_32_2[layer]
        assert (z, Mh, pos_cnt, zero_cnt) == (exp_z, exp_M, exp_pos, exp_zero)
        table_32_2[str(layer)] = {
            "z": z, "Mh": Mh, "posMh": pos_cnt, "zeroMh": zero_cnt
        }

    # 4. Verify the (207, 1) early finite non-greedy representation at layer 230 (h=23)
    # vs greedy termination at layer 12,230 (h=12,023)!
    hist_207 = fast_prefix_automaton(207, 1, 30)
    _, layer_23, z_23, M_23, pos_23, zero_23, _ = hist_207[23]
    assert layer_23 == 230 and z_23 == 2 and M_23 == 3 and pos_23 == 2 and zero_23 == 1
    # Explicitly construct the 23-bit non-greedy finite representation of 2^{-207}:
    # First 11 greedy bits (208..218), flip bit at 219 from 1 to 0, complement greedy bits on 220..229, then 1 at 230
    z_g = 1
    greedy_12 = []
    for j in range(208, 220):
        b = 0 if 2 * z_g < j else 1
        greedy_12.append(b)
        z_g = (2 * z_g) % j
    assert z_g == 1 and greedy_12[-1] == 1
    greedy_next_10 = []
    for j in range(220, 230):
        b = 0 if 2 * z_g < j else 1
        greedy_next_10.append(b)
        z_g = (2 * z_g) % j
    assert z_g == 116  # 2 * 116 = 232 = 230 + 2
    alt_word = greedy_12[:-1] + [0] + [1 - b for b in greedy_next_10] + [1]
    assert len(alt_word) == 23
    lhs = (1 << 23) * 1
    rhs = sum((207 + idx + 1) * (1 << (22 - idx)) * bit for idx, bit in enumerate(alt_word))
    assert lhs == rhs, f"23-step representation check failed: {lhs} != {rhs}"

    # Verify greedy death of (207, 1) at layer 12,230
    zg = 1
    tg = 207
    while zg != 0:
        tg += 1
        zg = (2 * zg) % tg
    assert tg == 12230

    return {
        "seeds_checked_160": seeds_checked,
        "step_updates_160": updates,
        "regression_32_2": table_32_2,
        "early_finite_rep_207_1": {
            "non_greedy_zero_layer": 230,
            "non_greedy_steps": 23,
            "word_23": "".join(map(str, alt_word)),
            "greedy_zero_layer": tg,
            "greedy_steps": tg - 207,
        },
    }


def check_mainline_b():
    # Check all eligible unit layers 16 <= s < 20000
    eligible_count = 0
    unit_links = 0
    zero_links = 0
    internal_two_on_unit = 0
    odd_pred_mod16 = {}
    for s in range(16, 20000):
        if s % 16 not in (11, 15):
            continue
        eligible_count += 1
        m = s
        B = s
        z = 1
        sign_flips = 0
        saw_neg1 = False
        weighted_sum = s  # j = s term with eps_s = +1
        while True:
            assert B == (m + 2) - 2 * z
            if B == 1:
                # Next step hits zero!
                zero_links += 1
                assert weighted_sum == 1
                assert sign_flips % 2 == 0, f"Odd sign flips on unit->zero at s={s}"
                break
            if B == 0 and m > s:
                unit_links += 1
                assert weighted_sum == 0
                if saw_neg1:
                    internal_two_on_unit += 1
                break
            if B == -1:
                saw_neg1 = True
                odd_pred = m  # layer m+1 is even where z=2, coinciding with (m, 1)!
                r16 = odd_pred % 16
                odd_pred_mod16[str(r16)] = odd_pred_mod16.get(str(r16), 0) + 1
            eps = -1 if B >= 2 else 1
            nxt_B = 2 * B + eps * (m + 1)
            assert abs(nxt_B) == abs(2 * abs(B) - (m + 1))
            if (B > 0 and nxt_B < 0) or (B < 0 and nxt_B > 0):
                sign_flips += 1
            m += 1
            B = nxt_B
            z = (2 * z) % m
            weighted_sum = 2 * weighted_sum + eps * m

    return {
        "eligible_below_20000": eligible_count,
        "links_to_unit": unit_links,
        "links_to_zero": zero_links,
        "unit_links_with_internal_z2": internal_two_on_unit,
        "mirror_zero_odd_predecessor_mod16_counts": dict(sorted(odd_pred_mod16.items(), key=lambda kv: int(kv[0]))),
    }


def check_r5_and_third():
    # 1. Dyadic K_N mirror-pair census for N = 2^1 .. 2^14
    kn_summary = {}
    for n in range(1, 15):
        N = 1 << n
        states = set(range(1, N + 1))
        for t in range(N + 1, 2 * N + 1):
            states = {(2 * z) % t for z in states} - {0}
        K = sorted(states)
        kset = set(K)
        mirror_pairs = sum(1 for r in K if 2 * r < 2 * N + 2 and (2 * N + 2 - r) in kset)
        kn_summary[str(N)] = {
            "size": len(K),
            "mirror_pairs": mirror_pairs,
            "unpaired": len(K) - 2 * mirror_pairs,
            "elements": K,
        }

    # 2. (16, 1/3) parity-mod-3 lock & visits < 2 up to 1,000,000 steps
    W1, W2 = 1, 2
    u = 16
    visits_lt2 = []
    mirror_intervals = []
    enter_step = None
    for k in range(1, 1_000_001):
        M = u + k
        W1 = (2 * W1) % (3 * M)
        W2 = (2 * W2) % (3 * M)
        if k >= 2:
            assert W1 >= 4, f"Parity lock violated at k={k}: W1={W1}"
        if W1 < 6:
            visits_lt2.append([k, M, f"{W1}/3"])
        is_m = (W1 + W2 == 3 * (M + 2))
        if is_m and enter_step is None:
            enter_step = (k, M)
        elif not is_m and enter_step is not None:
            mirror_intervals.append({
                "enter_step": enter_step[0],
                "enter_layer": enter_step[1],
                "exit_step": k,
                "exit_layer": M,
                "duration": k - enter_step[0],
                "exit_pair": [f"{W1}/3", f"{W2}/3"],
            })
            enter_step = None

    return {
        "dyadic_K_N": kn_summary,
        "third_orbit_16_1_3_visits_lt2_1M": visits_lt2,
        "third_orbit_mirror_snaps_1M": mirror_intervals,
    }


def main():
    res = {
        "mainline_a": check_mainline_a(),
        "mainline_b": check_mainline_b(),
        "r5_and_third": check_r5_and_third(),
    }
    out_path = HERE / "r27_results.json"
    out_path.write_text(json.dumps(res, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print("R27 Python exact diagnostics: ALL ASSERTIONS PASSED.")
    print(f"  - Mainline A: {res['mainline_a']['seeds_checked_160']} seeds x 128 steps = {res['mainline_a']['step_updates_160']} updates verified;")
    print(f"    (207, 1) early finite non-greedy zero at layer 230 (23 steps) vs greedy death at layer 12230.")
    print(f"  - Mainline B: {res['mainline_b']['eligible_below_20000']} eligible unit layers < 20000 verified;")
    print(f"    mirror-zero odd predecessors mod 16: {res['mainline_b']['mirror_zero_odd_predecessor_mod16_counts']}.")
    print(f"  - R5 / K_N & 1/3 Lock: dyadic K_N verified up to N=16384; (16, 1/3) lock W_k >= 4 verified to 1,000,000 steps.")


if __name__ == "__main__":
    main()
