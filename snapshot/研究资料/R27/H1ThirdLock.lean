import H1PrefixCount

/-!
# A177356 H1 — Round 27, Module 4: The `1/3`-Orbit Parity-Mod-3 Lock Barrier

Sharpens Proposition 9.2 of the preprint (`H1Squarefree.ew_ne_zero_one_third`) to test Mainline A:
1. Scaled `Q = 3` rumor dynamics `run3 u w0 k` (`W_k = 3 z_k`, `W_{k+1} = 2 W_k mod 3(u+k+1)`).
2. Exact parity-mod-3 lock (`run3_ge_four_forever`, `one_third_ge_four_from_step_two`):
   for every even `u ≥ 4`, any seed `w0 ≡ 1 (mod 3)` with `4 ≤ w0 ≤ 3u` satisfies `run3 u w0 k ≥ 4`
   (`z_k ≥ 4/3 > 1`) for ALL `k ≥ 0`; in particular `(u, 1/3)` never visits `[0, 1]` after step `1`.
3. Total formal `[0, 1]`-word obstruction (`no_formal_word_in_unit_interval`):
   for even `T` and `W ≡ 1 (mod 3)` with `W ≥ 4`, NOT A SINGLE formal binary word `w ∈ {0,1}^d`
   (`d ≥ 1`, greedy or non-greedy!) can satisfy `0 ≤ 2^d W - 3*(T*Cw w + Dw w) ≤ 3`.
4. Contrast with `z < 2` / §04's `M_h ≥ 2` (`third_visits_below_two`, `third_has_second_prefix`):
   on `(16, 1/3)` (`(18, 4/3)`), the orbit DOES visit `W = 5 < 6` (`z = 5/3 < 2`) at step `215`
   from `T = 18` (layer `233`), and at layer `235` (`h = 217`) a second extensible prefix
   satisfying `0 ≤ 2^h W - 3*(T*Cw w + Dw w) ≤ 3*(T+h+1)` EXISTS!
   This proves why Mainline A's `M_h ≥ 2` (using `(1, 2) ∩ ℤ = ∅`) strictly bypasses the
   parity-mod-3 lock that blocks `[0, 1]`-target arguments on `ℤ + 1/3`.
-/
namespace RumorH1.ThirdLock
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic
  RumorH1.FirstHit RumorH1.PrefixCount

/-- Scaled `Q = 3` rumor recursion: `W_k = 3 * z_k`, modulus `3 * (u + k + 1)`. -/
def run3 (u w0 : Nat) : Nat → Nat
  | 0 => w0
  | k + 1 => (2 * run3 u w0 k) % (3 * (u + k + 1))

/-- Greedy quotient bit on the scaled `Q = 3` orbit. -/
def bit3 (m w : Nat) : Nat :=
  if 2 * w < 3 * (m + 1) then 0 else 1

/-- Greedy quotient word of length `k` on the scaled `Q = 3` orbit. -/
def bits3 (u w0 : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => bit3 u w0 :: bits3 (u + 1) ((2 * w0) % (3 * (u + 1))) k

theorem run3_restart (u w0 k : Nat) :
    run3 u w0 (k + 1) = run3 (u + 1) ((2 * w0) % (3 * (u + 1))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (2 * run3 u w0 (k + 1)) % (3 * (u + (k + 1) + 1)) =
      (2 * run3 (u + 1) ((2 * w0) % (3 * (u + 1))) k) % (3 * (u + 1 + k + 1))
    rw [ih, show u + (k + 1) + 1 = u + 1 + k + 1 by omega]

theorem run3_add (u w0 a b : Nat) :
    run3 u w0 (a + b) = run3 (u + a) (run3 u w0 a) b := by
  induction a generalizing u w0 with
  | zero => simp [run3]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, run3_restart, ih,
      ← run3_restart, show (u + 1) + a = u + (a + 1) by omega]

theorem run3_le (u w0 : Nat) (hw : w0 ≤ 3 * u) (k : Nat) :
    run3 u w0 k ≤ 3 * (u + k) := by
  cases k with
  | zero => simpa [run3] using hw
  | succ k =>
    rw [run3]
    have hlt := Nat.mod_lt (2 * run3 u w0 k) (by omega : 0 < 3 * (u + k + 1))
    omega

/-- Exact mod-3 residue alternation `1, 2, 1, 2, ...` when `w0 % 3 = 1`. -/
theorem run3_mod3 {u w0 : Nat} (hw3 : w0 % 3 = 1) (k : Nat) :
    run3 u w0 k % 3 = if k % 2 = 0 then 1 else 2 := by
  induction k with
  | zero => simpa [run3] using hw3
  | succ k ih =>
    rw [run3]
    let W := run3 u w0 k
    let M := u + k + 1
    have hdiv := Nat.div_add_mod (2 * W) (3 * M)
    rw [Nat.mul_assoc 3 M] at hdiv
    change ((2 * W) % (3 * M)) % 3 = _
    by_cases hk : k % 2 = 0
    · have hW3 : W % 3 = 1 := by simpa [W, hk] using ih
      have hk1 : (k + 1) % 2 ≠ 0 := by omega
      simp only [hk1, ↓reduceIte]
      omega
    · have hW3 : W % 3 = 2 := by simpa [W, hk] using ih
      have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk1, ↓reduceIte]
      omega

/-- **Parity-Mod-3 Lock Theorem**:
    For every even layer `u` and every `w0` with `w0 % 3 = 1` and `4 ≤ w0 ≤ 3 * u`,
    the scaled `Q = 3` orbit satisfies `4 ≤ run3 u w0 k` (`z_k ≥ 4/3 > 1`) for ALL `k ≥ 0`! -/
theorem run3_ge_four_forever {u w0 : Nat} (hueven : u % 2 = 0)
    (hw3 : w0 % 3 = 1) (hw4 : 4 ≤ w0) (hwu : w0 ≤ 3 * u) (k : Nat) :
    4 ≤ run3 u w0 k := by
  induction k with
  | zero => exact hw4
  | succ k ih =>
    have hmod3 := run3_mod3 (u := u) hw3 (k + 1)
    have hle := run3_le u w0 hwu k
    rw [run3]
    let W := run3 u w0 k
    let M := u + k + 1
    change 4 ≤ (2 * W) % (3 * M)
    change (2 * W) % (3 * M) % 3 = _ at hmod3
    by_cases hlt : 2 * W < 3 * M
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have hsub : (2 * W) % (3 * M) = 2 * W - 3 * M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [M]; omega)]
      rw [hsub] at hmod3 ⊢
      by_cases hk1 : (k + 1) % 2 = 0
      · simp only [hk1, ↓reduceIte] at hmod3
        have hMeven : M % 2 = 0 := by dsimp only [M]; omega
        omega
      · simp only [hk1, ↓reduceIte] at hmod3
        have hModd : M % 2 = 1 := by dsimp only [M]; omega
        omega

/-- **Permanent `[0, 1]` Avoidance on `(u, 1/3)`**:
    For every even `u ≥ 4`, `(u, 1/3)` (`w0 = 1`) visits `2/3` at step `1`, `4/3` at step `2`,
    and satisfies `4 ≤ run3 u 1 k` (`z_k ≥ 4/3 > 1`) for ALL `k ≥ 2`! -/
theorem one_third_ge_four_from_step_two {u : Nat} (hu4 : 4 ≤ u) (hueven : u % 2 = 0) :
    run3 u 1 1 = 2 ∧ run3 u 1 2 = 4 ∧ ∀ k, 2 ≤ k → 4 ≤ run3 u 1 k := by
  have h1 : run3 u 1 1 = 2 := by
    change (2 * 1) % (3 * (u + 1)) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : run3 u 1 2 = 4 := by
    change (2 * run3 u 1 1) % (3 * (u + 2)) = 4
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨h1, h2, ?_⟩
  intro k hk2
  have hshift : run3 u 1 k = run3 (u + 2) 4 (k - 2) := by
    have hk_eq : k = 2 + (k - 2) := by omega
    conv => lhs; rw [hk_eq]
    rw [run3_add u 1 2 (k - 2), h2]
  rw [hshift]
  exact run3_ge_four_forever (by omega) (by decide) (by decide) (by omega) (k - 2)

/-- **Total Formal `[0, 1]`-Word Obstruction**:
    At any even layer `T` and any state `W ≥ 4` with `W % 3 = 1` (including every observation
    state of `(16, 1/3)` at `T = 2*N ≥ 18` and all `N` seeds `3a + 1` at layer `N` evolved to `2*N`),
    NO formal binary word `w ∈ {0,1}^d` (`d ≥ 1`, greedy or non-greedy!) can ever land in `[0, 3]`,
    i.e. `0 ≤ 2^d * (W/3) - (T * C(w) + D(w)) ≤ 1` has ZERO solutions! -/
theorem no_formal_word_in_unit_interval {T W : Nat} (hTeven : T % 2 = 0)
    (hW3 : W % 3 = 1) (hW4 : 4 ≤ W) :
    ∀ {w : List Nat} {R : Nat}, Binary w → 1 ≤ w.length → R ≤ 3 →
      2 ^ w.length * W ≠ 3 * weight T w + R := by
  have pow2_mod3 : ∀ d : Nat, (2 ^ d * W) % 3 = if d % 2 = 0 then 1 else 2 := by
    intro d
    induction d with
    | zero => simpa using hW3
    | succ d ih =>
      rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ d) 2]
      by_cases hd : d % 2 = 0
      · simp only [hd, ↓reduceIte] at ih
        have hd1 : (d + 1) % 2 ≠ 0 := by omega
        simp only [hd1, ↓reduceIte]
        omega
      · simp only [hd, ↓reduceIte] at ih
        have hd1 : (d + 1) % 2 = 0 := by omega
        simp only [hd1, ↓reduceIte]
        omega
  intro w
  -- Strong induction on `w.length`
  suffices hlen_ind : ∀ d : Nat, 1 ≤ d → ∀ w : List Nat, ∀ R : Nat,
      Binary w → w.length = d → R ≤ 3 → 2 ^ d * W ≠ 3 * weight T w + R by
    intro R hbw h1 hR3
    exact hlen_ind w.length h1 w R hbw rfl hR3
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd1 w R hbw hlen hR3 heq
    have hRmod : R % 3 = if d % 2 = 0 then 1 else 2 := by
      have hm := pow2_mod3 d
      rw [heq] at hm
      omega
    have hsplit' : ∃ u b, w = u ++ [b] ∧ Binary u ∧ (b = 0 ∨ b = 1) ∧ u.length + 1 = d := by
      have haux : ∀ xs : List Nat, 0 < xs.length → ∃ u b, xs = u ++ [b] := by
        intro xs hxs
        induction xs with
        | nil => simp at hxs
        | cons a xs ihx =>
          cases xs with
          | nil => exact ⟨[], a, rfl⟩
          | cons c cs =>
            obtain ⟨u, b, hub⟩ := ihx (by simp)
            exact ⟨a :: u, b, by simp [hub]⟩
      obtain ⟨u, b, rfl⟩ := haux w (by omega)
      refine ⟨u, b, rfl, fun x hx => hbw x (by simp [hx]),
        hbw b (by simp), by simpa using hlen⟩
    obtain ⟨u, b, rfl, hbu, hb01, hulen⟩ := hsplit'
    rw [weight_append_bit, show u.length = d - 1 by omega,
      show T + (d - 1) + 1 = T + d by omega] at heq
    have hpow : 2 ^ d * W = 2 * (2 ^ (d - 1) * W) := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv => lhs; rw [hd_eq]
      rw [Nat.pow_succ]
      grind
    rw [hpow] at heq
    by_cases hdeven : d % 2 = 0
    · simp only [hdeven, ↓reduceIte] at hRmod
      have hR1 : R = 1 := by omega
      subst R
      rcases hb01 with rfl | rfl <;> omega
    · simp only [hdeven, ↓reduceIte] at hRmod
      have hR2 : R = 2 := by omega
      subst R
      rcases hb01 with rfl | rfl
      · -- `b = 0`: divide by `2`!
        have heq_half : 2 ^ (d - 1) * W = 3 * weight T u + 1 := by omega
        by_cases hd_one : d = 1
        · subst d
          have hu_nil : u = [] := List.length_eq_zero_iff.mp (by omega)
          subst u
          simp [weight, Cw, Dw] at heq_half
          omega
        · exact ih (d - 1) (by omega) (by omega) u 1 hbu (by omega) (by decide) heq_half
      · -- `b = 1`: `3 * (T + d) + 2` is odd because `T` is even and `d` is odd!
        omega

/-! ## Contrast: `(16, 1/3)` DOES Visit `z < 2` and Develops a Second Extensible Prefix! -/

theorem bits3_affine (u w0 : Nat) (hw : w0 ≤ 3 * u) (k : Nat) :
    run3 u w0 k + 3 * weight u (bits3 u w0 k) = 2 ^ k * w0 ∧
      Binary (bits3 u w0 k) ∧ (bits3 u w0 k).length = k := by
  induction k generalizing u w0 with
  | zero =>
    simp [run3, bits3, weight, Cw, Dw, Binary]
  | succ k ih =>
    let w1 := (2 * w0) % (3 * (u + 1))
    have hw1 : w1 ≤ 3 * (u + 1) :=
      Nat.le_of_lt (Nat.mod_lt _ (by omega))
    obtain ⟨haff, hbin, hlen⟩ := ih (u + 1) w1 hw1
    rw [run3_restart, bits3]
    have hb01 : bit3 u w0 = 0 ∨ bit3 u w0 = 1 := by
      unfold bit3; split <;> simp
    have hbin' : Binary (bit3 u w0 :: bits3 (u + 1) w1 k) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hb01
      · exact hbin x hxt
    have hlen' : (bit3 u w0 :: bits3 (u + 1) w1 k).length = k + 1 := by
      simp [hlen]
    have hstep : w1 + 3 * (u + 1) * bit3 u w0 = 2 * w0 := by
      dsimp only [w1]
      unfold bit3
      by_cases hlt : 2 * w0 < 3 * (u + 1)
      · simp [hlt, Nat.mod_eq_of_lt hlt]
      · simp only [hlt, ↓reduceIte, Nat.mul_one]
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    have hw_cons : weight u (bit3 u w0 :: bits3 (u + 1) w1 k) =
        bit3 u w0 * (u + 1) * 2 ^ k + weight (u + 1) (bits3 (u + 1) w1 k) := by
      unfold weight
      simp only [Cw, Dw, hlen]
      grind
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    refine ⟨?_, hbin', hlen'⟩
    rw [hw_cons, hpow]
    have hmulQ := congrArg (fun x => 2 ^ k * x) hstep
    grind

/-- While `(18, 4/3)` (step 2 of `(16, 1/3)`) NEVER enters `[0, 1]` and admits NO formal `[0, 1]`-word,
    it visits `W = 5 < 6` (`z = 5/3 < 2`) at step `215` (layer `233`), and by step `217` (layer `235`)
    it ALREADY possesses TWO distinct extensible binary prefixes in `[0, T + h + 1]`! -/
theorem third_visits_below_two_and_splits :
    run3 18 4 215 = 5 ∧
    ∃ w1 w2 : List Nat,
      Binary w1 ∧ Binary w2 ∧ w1.length = 217 ∧ w2.length = 217 ∧ w1 ≠ w2 ∧
      3 * weight 18 w1 ≤ 2 ^ 217 * 4 ∧
      2 ^ 217 * 4 ≤ 3 * weight 18 w1 + 3 * (18 + 217 + 1) ∧
      3 * weight 18 w2 ≤ 2 ^ 217 * 4 ∧
      2 ^ 217 * 4 ≤ 3 * weight 18 w2 + 3 * (18 + 217 + 1) := by
  have hc1 : run3 18 4 55 = 44 := by decide
  have hc2 : run3 73 44 55 = 382 := by decide
  have hc3 : run3 128 382 55 = 311 := by decide
  have hc4 : run3 183 311 49 = 352 := by decide
  have hw214 : run3 18 4 214 = 352 := by
    rw [show (214 : Nat) = 55 + (55 + (55 + 49)) by rfl,
      run3_add 18 4 55, hc1, show 18 + 55 = 73 by rfl,
      run3_add 73 44 55, hc2, show 73 + 55 = 128 by rfl,
      run3_add 128 382 55, hc3, show 128 + 55 = 183 by rfl, hc4]
  have hhit : run3 18 4 215 = 5 := by
    rw [show (215 : Nat) = 214 + 1 by rfl, run3_add 18 4 214 1, hw214]
    decide
  refine ⟨hhit, ?_⟩
  obtain ⟨haff1, hbin1, hlen1⟩ := bits3_affine 18 4 (by decide) 217
  obtain ⟨haff214, hbin_u, hlen_u⟩ := bits3_affine 18 4 (by decide) 214
  have hrun217_le : run3 18 4 217 ≤ 3 * (18 + 217) := run3_le 18 4 (by decide) 217
  have hbin2 : Binary (bits3 18 4 214 ++ [0, 1, 1]) := by
    intro x hx
    rcases List.mem_append.mp hx with hxu | hxt
    · exact hbin_u x hxu
    · simp at hxt
      rcases hxt with rfl | rfl | rfl <;> simp
  have hlen2 : (bits3 18 4 214 ++ [0, 1, 1]).length = 217 := by
    rw [List.length_append, hlen_u]
    rfl
  have hpow : 2 ^ 217 = 8 * 2 ^ 214 := by
    rw [show (217 : Nat) = 214 + 3 by rfl, Nat.pow_add,
      show 2 ^ 3 = 8 by rfl, Nat.mul_comm]
  have hw2_eq : 3 * weight 18 (bits3 18 4 214 ++ [0, 1, 1]) + 707 = 2 ^ 217 * 4 := by
    have hext1 : weight 18 (bits3 18 4 214 ++ [0]) = 2 * weight 18 (bits3 18 4 214) := by
      rw [weight_append_bit]; simp
    have hext2 : weight 18 ((bits3 18 4 214 ++ [0]) ++ [1]) =
        2 * weight 18 (bits3 18 4 214 ++ [0]) + 234 := by
      rw [weight_append_bit, List.length_append, hlen_u]
      simp only [List.length_singleton]
    have hext3 : weight 18 (((bits3 18 4 214 ++ [0]) ++ [1]) ++ [1]) =
        2 * weight 18 ((bits3 18 4 214 ++ [0]) ++ [1]) + 235 := by
      rw [weight_append_bit, List.length_append, List.length_append, hlen_u]
      simp only [List.length_singleton]
    have hassoc : bits3 18 4 214 ++ [0, 1, 1] =
        (((bits3 18 4 214 ++ [0]) ++ [1]) ++ [1]) := by
      simp [List.append_assoc]
    rw [hassoc, hext3, hext2, hext1, hpow]
    rw [hw214] at haff214
    generalize 2 ^ 214 = P at haff214 ⊢
    grind
  rw [hpow] at haff1 hw2_eq ⊢
  generalize 2 ^ 214 = P at haff1 hw2_eq ⊢
  have hne : bits3 18 4 217 ≠ bits3 18 4 214 ++ [0, 1, 1] := by
    intro heq
    rw [heq] at haff1
    omega
  refine ⟨bits3 18 4 217, bits3 18 4 214 ++ [0, 1, 1],
    hbin1, hbin2, hlen1, hlen2, hne, ?_, ?_, ?_, ?_⟩ <;> omega

end RumorH1.ThirdLock
