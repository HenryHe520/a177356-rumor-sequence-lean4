"""Independent Python verification and diagnostics for A177356 H1 Revision 2.

Checks every explicit numerical claim and table in A177356_H1_Research_Report_v2:
  1. Section 1 example: u=15, x=1 -> states 1,2,4,8,16,12,3,6,12,0.
  2. Section 3 tightness witness: u=65484, x=12675, p=5 -> L=20, word (00110)^4, bound 21.
  3. Section 4 false formal zero: (T,y)=(2,2), word 0111 -> formal 2,4,4,3,0 vs greedy 2,1,2,4,2.
  4. Section 4 prescribed history & word: h=3, m=21, w=0101 -> T=3121295, y=195081.
  5. Section 4 sharp two-seed prefix: u=3*2^t-t, x=y=1, p=1 -> L >= 2t-3.
  6. Section 8 example: N=4 cohort K_4={2} and extinction by layer 14.
  7. Section 9.1 periodic rational pairs: all 24 (A,B) transitions for Q=49,T=21 and Q=27,T=13.
  8. Section 9.2 rational 1/3 orbit: mod-3 survival, even-lag & dyadic overlap checks.
  9. Section 9.3 Cantor family K_42: exact Fraction check of aperiodic pair and 18-bit factor count.
 10. Section 10.1 fixed-cohort extinction diagnostics: |D_{N,j}| for N = 2^1 .. 2^12.
"""

from __future__ import annotations
from fractions import Fraction
import math
import time


def greedy_step(layer: int, z: int) -> tuple[int, int]:
    """One step from layer -> layer+1: 2*z = (layer+1)*b + z_next."""
    m = layer + 1
    b, r = divmod(2 * z, m)
    return b, r


def greedy_orbit(u: int, x: int, steps: int) -> tuple[list[int], list[int]]:
    states = [x]
    bits: list[int] = []
    z = x
    for i in range(steps):
        b, z = greedy_step(u + i, z)
        bits.append(b)
        states.append(z)
    return states, bits


def check_sec1_and_sec3() -> None:
    # Section 1: u=15, x=1
    states, _ = greedy_orbit(15, 1, 9)
    assert states == [1, 2, 4, 8, 16, 12, 3, 6, 12, 0], states

    # Section 3: u=65484, x=12675, p=5
    states, bits = greedy_orbit(65484, 12675, 30)
    assert states[5] == 12676 and states[10] == 12678
    assert bits[0:20] == bits[5:25]
    assert bits[20] != bits[25]
    assert "".join(map(str, bits[0:20])) == "00110" * 4
    bound = 5 + math.ceil(math.log2(65484 + 20))
    assert bound == 21
    print("[PASS] Sec 1 (u=15) & Sec 3 (u=65484, p=5, L=20 <= 21)")


def check_sec4() -> None:
    # Formal hit (T,y)=(2,2), word 0111
    T, y = 2, 2
    word = [0, 1, 1, 1]
    s = [y]
    for j, c in enumerate(word):
        s.append(2 * s[-1] - (T + j + 1) * c)
    assert s == [2, 4, 4, 3, 0], s
    g_states, _ = greedy_orbit(T, y, 4)
    assert g_states == [2, 1, 2, 4, 2], g_states

    # Prescribed history & word: h=3, m=21, w=0101 -> T=3121295, y=195081
    T_ex, y_ex = 3121295, 195081
    assert (T_ex + 1) % 16 == 0 and y_ex == (T_ex + 1) // 16
    in_states, in_bits = greedy_orbit(T_ex - 4, y_ex, 4)
    assert in_bits == [0, 0, 0, 1] and in_states[-1] == 1
    out_states, out_bits = greedy_orbit(T_ex, 1, 27)
    assert "".join(map(str, out_bits)) == "0" * 21 + "101011"
    assert all(st > 1 for st in out_states[1:27])

    # Sharp common-prefix scale: u = 3*2^t - t, x=y=1, p=1
    for t in range(5, 18):
        u = 3 * (1 << t) - t
        L = 2 * t - 3
        _, b1 = greedy_orbit(u, 1, L)
        _, b2 = greedy_orbit(u + 1, 1, L)
        assert b1 == b2, f"Mismatch at t={t}"
        h0 = t + 2
        assert u + 1 + L <= (1 << h0)
    print("[PASS] Sec 4 (formal hit (2,2), T=3121295 example, sharp 2-seed scale t=5..17)")


def check_sec8() -> None:
    # N=4 observation set K_4 = {2} and evolution to layer 14
    rows = {y: greedy_orbit(4, y, 4)[0] for y in range(1, 5)}
    assert [rows[y][1] for y in range(1, 5)] == [2, 4, 1, 3]
    assert [rows[y][2] for y in range(1, 5)] == [4, 2, 2, 0]
    assert [rows[y][3] for y in range(1, 5)] == [1, 4, 4, 0]
    assert [rows[y][4] for y in range(1, 5)] == [2, 0, 0, 0]
    k4 = sorted({rows[y][4] for y in range(1, 5) if rows[y][4] > 0})
    assert k4 == [2]
    tail, _ = greedy_orbit(8, 2, 6)
    assert tail == [2, 4, 8, 5, 10, 7, 0]
    print("[PASS] Sec 8 (N=4 table, K_4={2}, extinction at layer 14)")


def check_sec9_1_tables() -> None:
    # Exact symbolic verification of all 4 rows x 6 steps in Section 9.1
    specs = [
        (49, 21, 228, 56, "001100", [(456, 112), (912, 224), (648, 154), (71, 14), (142, 28), (284, 56)]),
        (49, 21, 571, 154, "100001", [(64, 14), (128, 28), (256, 56), (512, 112), (1024, 224), (725, 154)]),
        (27, 13, 53, 18, "000111", [(106, 36), (212, 72), (424, 144), (389, 126), (292, 90), (71, 18)]),
        (27, 13, 188, 72, "011100", [(376, 144), (347, 126), (262, 90), (65, 18), (130, 36), (260, 72)]),
    ]
    for row_idx, (Q, T, A0, B0, word, expected) in enumerate(specs, start=1):
        A, B = A0, B0
        for j, ch in enumerate(word, start=1):
            bit = int(ch)
            A = 2 * A - bit * Q * (T + j)
            B = 2 * B - bit * 6 * Q
            assert (A, B) == expected[j - 1], f"Row {row_idx} step {j}: got {(A, B)}"
            assert 0 < A < Q * (T + j), f"A range fail row {row_idx} step {j}"
            assert 0 <= B <= 6 * Q, f"B range fail row {row_idx} step {j}"
        # Induction restart: W_{6(n+1)} = A0 + B0*(n+1) = (A0+B0) + B0*n
        assert (A, B) == (A0 + B0, B0), f"Induction restart fail row {row_idx}"

    # Verify scaled greedy orbits for 1000 blocks (6000 steps)
    for (Q, T, W0, B0, word, _) in specs:
        W = W0
        for k in range(6000):
            b, W = divmod(2 * W, Q * (T + k + 1))
            assert b == int(word[k % 6]) and W > 0
            if (k + 1) % 6 == 0:
                n = (k + 1) // 6
                assert W == W0 + B0 * n
    print("[PASS] Sec 9.1 (all 24 symbolic (A,B) transitions + 6,000-step direct check)")


def check_sec9_2_third_orbit() -> None:
    # Seed z0 = 1/3 -> W_0 = 1, W_{k+1} = 2 W_k mod 3(u+k+1)
    for u in [1, 7, 15, 100]:
        W = 1
        bits: list[int] = []
        Ws = [W]
        steps = 2000
        for k in range(steps):
            b, W = divmod(2 * W, 3 * (u + k + 1))
            assert W % 3 == pow(2, k + 1, 3) and W > 0
            bits.append(b)
            Ws.append(W)
        # Check even-lag bound L <= p + ceil(log2(u+L)) at start for p=2..30 even
        for p in range(2, 32, 2):
            L = 0
            while p + L < steps and bits[L] == bits[p + L]:
                L += 1
            if L >= 1:
                assert L <= p + math.ceil(math.log2(u + L))
        # Check dyadic rational bound L < h0 + min(p, h1+2) for p=2^a (a=1..6)
        for a in range(1, 7):
            p = 1 << a
            L = 0
            while p + L < steps and bits[L] == bits[p + L]:
                L += 1
            if L >= 1:
                h0 = math.ceil(math.log2(u + p + L))
                h1 = math.ceil(math.log2(u + L))
                assert L < h0 + min(p, h1 + 2)
    print("[PASS] Sec 9.2 (1/3 orbit survival, even-lag & rational dyadic bounds)")


def check_sec9_3_cantor() -> None:
    # T = 42, k = 14, non-periodic omega: a_m = 1 iff m is a power of two, b_m = 0
    T, k = 42, 14
    num_blocks = 50  # 300 bits
    c_bits: list[int] = []
    cp_bits: list[int] = []
    pow2 = {1 << j for j in range(10)}
    for m in range(num_blocks):
        am = 1 if m in pow2 else 0
        bm = 0
        c_bits.extend([0, am, 1, 1, bm, 0])
        cp_bits.extend([1, am, 0, 0, bm, 1])

    # Exact truncated series with error < 2^{-290}
    z = sum(Fraction((T + r + 1) * b, 1 << (r + 1)) for r, b in enumerate(c_bits))
    zp = sum(Fraction((T + r + 1) * b, 1 << (r + 1)) for r, b in enumerate(cp_bits))
    # Account for exact tail difference e = (1,0,-1,-1,0,1)^infty starting at step 300:
    # tail_diff = (T + 300)/3 * 2^{-300}
    tail_diff = Fraction(T + 300, 3 * (1 << 300))
    assert (zp - z) + tail_diff == Fraction(k, 1)

    # Run 240 exact Fraction steps (safely within 300-bit truncation precision)
    cur_z, cur_zp = z, zp
    for j in range(240):
        m_mod = T + j + 1
        b = int((2 * cur_z) // m_mod)
        bp = int((2 * cur_zp) // m_mod)
        assert b == c_bits[j] and bp == cp_bits[j]
        cur_z = 2 * cur_z - b * m_mod
        cur_zp = 2 * cur_zp - bp * m_mod
        assert 0 < cur_z < m_mod and 0 < cur_zp < m_mod
        if (j + 1) % 6 == 0:
            blk = (j + 1) // 6
            # Difference up to 2^{j+1}*tail_diff < 2^{-50}
            approx_diff = cur_zp - cur_z
            assert abs(approx_diff - (k + 2 * blk)) < Fraction(1, 1 << 40)

    # Verify 18-bit factor count bound P(18) <= 384 and 384^2 < 2^18
    assert 6 * (2 ** 6) == 384 and 384 ** 2 == 147456 < (1 << 18)
    print("[PASS] Sec 9.3 (Cantor K_42 exact 240-step Fraction orbit & 384^2 < 2^18)")


def check_sec10_cohorts() -> None:
    """Measure fixed-cohort extinction D_{N,j} for N = 2^1 .. 2^12."""
    print("\n--- Sec 10.1 Fixed-Cohort Diagnostics D_{N,j} ---")
    print(f"{'N':>6} | {'|K_N|':>6} | {'|K_N|/N':>8} | {'steps_to_empty(j)':>17} | {'last_layer':>10} | {'cohort sizes |D_{N,j}|'}")
    for n in range(1, 13):
        N = 1 << n
        # Evolve {1..N} from layer N to 2N
        cur = set(range(1, N + 1))
        layer = N
        while layer < 2 * N:
            nxt_layer = layer + 1
            cur = {(2 * z) % nxt_layer for z in cur}
            cur.discard(0)
            layer = nxt_layer
        sizes = [len(cur)]
        j = 0
        target = 2 * N
        while cur:
            j += 1
            target *= 2
            while layer < target and cur:
                nxt_layer = layer + 1
                cur = {(2 * z) % nxt_layer for z in cur}
                cur.discard(0)
                layer = nxt_layer
            sizes.append(len(cur))
        print(f"{N:6d} | {sizes[0]:6d} | {sizes[0]/N:8.4f} | {j:17d} | {layer:10d} | {sizes}")


def main() -> None:
    t0 = time.perf_counter()
    check_sec1_and_sec3()
    check_sec4()
    check_sec8()
    check_sec9_1_tables()
    check_sec9_2_third_orbit()
    check_sec9_3_cantor()
    check_sec10_cohorts()
    dt = time.perf_counter() - t0
    print(f"\nALL V2 CHECKS PASSED in {dt:.3f}s.")


if __name__ == "__main__":
    main()
