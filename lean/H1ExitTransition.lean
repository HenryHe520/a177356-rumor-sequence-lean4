import H1ExitRecurrence

/-!
# A177356 H1 — round 17: transition shapes between adjacent exits

This file develops P0-A (the exact adjacent-exit shape), P0-B (the two
common integer coordinates), and P0-C (existence of the next exit on a
non-terminating orbit).  It builds only on the existing Std-only modules.
-/
namespace RumorH1.ExitTransition
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.MatchBounds
  RumorH1.ExitRecurrence

def Adj (P : Nat → Prop) (i j : Nat) : Prop :=
  i < j ∧ P i ∧ P j ∧ ∀ n, i < n → n < j → ¬ P n

def flip (u x i : Nat) : Nat :=
  if digit u x i = digit u x (i + 1) then 0 else 1

def Shape (u x i j a m k : Nat) : Prop :=
  1 ≤ a ∧ ¬ (a = 2 ∧ m = 0) ∧ j = i + 1 + a + m + 3*k ∧
  flip u x i = 0 ∧
  (∀ n < a, flip u x (i + 1 + n) = 1) ∧
  (∀ n < m, flip u x (i + 1 + a + n) = 0) ∧
  ∀ n < k, let v := i + 1 + a + m + 3*n
           flip u x v = 0 ∧ flip u x (v + 1) = 1 ∧ flip u x (v + 2) = 1

@[simp] private theorem flip_apply (u x i : Nat) :
    flip u x i = if digit u x i = digit u x (i + 1) then 0 else 1 := rfl

private theorem digit_binary (u x i : Nat) :
    digit u x i = 0 ∨ digit u x i = 1 := by
  unfold digit bit
  split <;> simp

private theorem digit_le_one (u x i : Nat) : digit u x i ≤ 1 := by
  rcases digit_binary u x i with h | h <;> omega

private theorem flip_binary (u x i : Nat) :
    flip u x i = 0 ∨ flip u x i = 1 := by
  unfold flip
  split <;> simp

private theorem flip_eq_zero_iff (u x i : Nat) :
    flip u x i = 0 ↔ digit u x i = digit u x (i + 1) := by
  by_cases h : digit u x i = digit u x (i + 1)
  · simp [flip, h]
  · simp [flip, h]

private theorem flip_eq_one_iff (u x i : Nat) :
    flip u x i = 1 ↔ digit u x i ≠ digit u x (i + 1) := by
  by_cases h : digit u x i = digit u x (i + 1)
  · simp [flip, h]
  · simp [flip, h]

/-- The two-bit predicate `d_i d_{i+1} = 01`, equivalently `R(i)`. -/
def RP (u x i : Nat) : Prop :=
  flip u x i = 0 ∧ flip u x (i + 1) = 1

private theorem exitAt_imp_RP {u x i : Nat} (h : ExitAt u x i) : RP u x i := by
  unfold ExitAt at h
  rcases h with ⟨h1, h2, _⟩
  unfold RP
  constructor
  · exact (flip_eq_zero_iff u x i).mpr h1
  · exact (flip_eq_one_iff u x (i + 1)).mpr h2

private theorem RP_digit_eq {u x i : Nat} (h : RP u x i) :
    digit u x i = digit u x (i + 1) :=
  (flip_eq_zero_iff u x i).mp h.1

private theorem RP_digit_ne {u x i : Nat} (h : RP u x i) :
    digit u x (i + 1) ≠ digit u x (i + 2) :=
  (flip_eq_one_iff u x (i + 1)).mp h.2

private theorem RP_mk_from_digits {u x i : Nat}
    (h1 : digit u x i = digit u x (i + 1))
    (h2 : digit u x (i + 1) ≠ digit u x (i + 2)) : RP u x i := by
  constructor
  · exact (flip_eq_zero_iff u x i).mpr h1
  · exact (flip_eq_one_iff u x (i + 1)).mpr h2

private theorem exists_minimal_pos_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, 1 ≤ k ∧ k ≤ M ∧ P k) :
    ∃ k, 1 ≤ k ∧ k ≤ M ∧ P k ∧ ∀ t, 1 ≤ t → t < k → ¬ P t := by
  induction M with
  | zero =>
    rcases h with ⟨k, hk1, hk0, _⟩
    omega
  | succ M ih =>
    by_cases hprev : ∃ k, 1 ≤ k ∧ k ≤ M ∧ P k
    · rcases ih hprev with ⟨k, hk1, hkM, hP, hmin⟩
      exact ⟨k, hk1, by omega, hP, hmin⟩
    · rcases h with ⟨k, hk1, hkle, hP⟩
      have hnotle : ¬ k ≤ M := by
        intro hkM
        exact hprev ⟨k, hk1, hkM, hP⟩
      have hkEq : k = M + 1 := by omega
      have hP' : P (M + 1) := by rwa [hkEq] at hP
      refine ⟨M + 1, by omega, by omega, hP', ?_⟩
      intro t ht1 htlt hPt
      exact hprev ⟨t, ht1, by omega, hPt⟩

/-- Decomposition between adjacent `RP` positions. -/
private theorem adjacent_R_decomp {u x i r : Nat}
    (hi : RP u x i) (hr : RP u x r) (hir : i < r)
    (hno : ∀ n, i < n → n < r → ¬ RP u x n) :
    ∃ a m, 1 ≤ a ∧ r = i + 1 + a + m ∧
      flip u x i = 0 ∧
      (∀ n < a, flip u x (i + 1 + n) = 1) ∧
      (∀ n < m, flip u x (i + 1 + a + n) = 0) := by
  have hr_ge_2 : i + 2 ≤ r := by
    have hne : r ≠ i + 1 := by
      intro heq
      have h0 := hr.1
      rw [heq] at h0
      have h1 := hi.2
      omega
    omega
  let M := r - i - 1
  have hMpos : 1 ≤ M := by dsimp only [M]; omega
  have hex : ∃ k, 1 ≤ k ∧ k ≤ M ∧ flip u x (i + 1 + k) = 0 := by
    refine ⟨M, hMpos, Nat.le_refl M, ?_⟩
    have hIdx : i + 1 + M = r := by dsimp only [M]; omega
    rw [hIdx]
    exact hr.1
  rcases exists_minimal_pos_le
      (P := fun k => flip u x (i + 1 + k) = 0) (M := M) hex with
    ⟨a, ha_pos, ha_le, ha_zero, ha_min⟩
  let s := i + 1 + a
  let m := r - s
  have hs_le_r : s ≤ r := by dsimp only [s]; omega
  have hstepA : ∀ n < a, flip u x (i + 1 + n) = 1 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · subst hn0
      simpa using hi.2
    · have hnot0 : flip u x (i + 1 + n) ≠ 0 := by
        intro hz
        exact ha_min n hn_pos hn hz
      rcases flip_binary u x (i + 1 + n) with h | h
      · exact False.elim (hnot0 h)
      · exact h
  have hstepM : ∀ n < m, flip u x (i + 1 + a + n) = 0 := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa using ha_zero
    | succ n ih =>
      intro hn
      have hnlt : n < m := by omega
      have hprev := ih hnlt
      have hprev' : flip u x (i + 1 + a + n) = 0 := hprev
      have ht_i : i < i + 1 + a + n := by omega
      have ht_r : i + 1 + a + n < r := by
        dsimp only [m, s] at hn ⊢
        omega
      have hnotRP : ¬ RP u x (i + 1 + a + n) := hno _ ht_i ht_r
      have hnext : flip u x (i + 1 + a + n + 1) = 0 := by
        by_cases h1 : flip u x (i + 1 + a + n + 1) = 1
        · exfalso
          exact hnotRP ⟨hprev', h1⟩
        · rcases flip_binary u x (i + 1 + a + n + 1) with h | h
          · exact h
          · exact False.elim (h1 h)
      have hIdx : i + 1 + a + (n + 1) = i + 1 + a + n + 1 := by omega
      rw [hIdx]
      exact hnext
  refine ⟨a, m, ha_pos, ?_, hi.1, ?_, hstepM⟩
  · dsimp only [m, s]
    omega
  · intro n hn
    exact hstepA n hn

private theorem adjacent_R_exit_iff {u x i r a m : Nat}
    (ha : 1 ≤ a) (hr_eq : r = i + 1 + a + m)
    (hi : RP u x i)
    (hA : ∀ n < a, flip u x (i + 1 + n) = 1)
    (hM : ∀ n < m, flip u x (i + 1 + a + n) = 0)
    (hr : RP u x r) :
    ¬ ExitAt u x i ↔ (a = 2 ∧ m = 0) := by
  have hdi_eq : digit u x i = digit u x (i + 1) := RP_digit_eq hi
  have hdi1_ne : digit u x (i + 1) ≠ digit u x (i + 2) := RP_digit_ne hi
  have mkExit : ∀ q, q < 3 →
      digit u x (i + q) ≠ digit u x (i + 3 + q) → ExitAt u x i := by
    intro q hq hne
    unfold ExitAt
    exact ⟨hdi_eq, hdi1_ne, ⟨q, hq, hne⟩⟩
  constructor
  · intro hnotE
    apply Classical.byContradiction
    intro hnePair
    by_cases ha1 : a = 1
    · have hf2zero : flip u x (i + 2) = 0 := by
        by_cases hm : 0 < m
        · have hh := hM 0 hm
          simpa [ha1, Nat.add_assoc] using hh
        · have hm0 : m = 0 := by omega
          have hr2 : r = i + 2 := by
            rw [hr_eq, ha1, hm0]
          have hz := hr.1
          rwa [hr2] at hz
      have hd23 : digit u x (i + 2) = digit u x (i + 3) :=
        (flip_eq_zero_iff u x (i + 2)).mp hf2zero
      have b0 := digit_le_one u x i
      have b1 := digit_le_one u x (i + 1)
      have b2 := digit_le_one u x (i + 2)
      have b3 := digit_le_one u x (i + 3)
      have hneq : digit u x i ≠ digit u x (i + 3) := by omega
      exact hnotE (mkExit 0 (by omega) (by simpa using hneq))
    · by_cases ha2 : a = 2
      · have hmpos : 0 < m := by
          apply Nat.pos_of_ne_zero
          intro hm0
          exact hnePair ⟨ha2, hm0⟩
        have hf3zero : flip u x (i + 3) = 0 := by
          have hh := hM 0 hmpos
          simpa [ha2, Nat.add_assoc] using hh
        have hf4zero : flip u x (i + 4) = 0 := by
          by_cases hm1 : 1 < m
          · have hh := hM 1 hm1
            simpa [ha2, Nat.add_assoc] using hh
          · have hm1eq : m = 1 := by omega
            have hr4 : r = i + 4 := by
              rw [hr_eq, ha2, hm1eq]
            have hz := hr.1
            rwa [hr4] at hz
        have hf2one : flip u x (i + 2) = 1 := by
          have hh := hA 1 (by omega)
          simpa using hh
        have hd23ne : digit u x (i + 2) ≠ digit u x (i + 3) :=
          (flip_eq_one_iff u x (i + 2)).mp hf2one
        have hd34 : digit u x (i + 3) = digit u x (i + 4) :=
          (flip_eq_zero_iff u x (i + 3)).mp hf3zero
        have hd45 : digit u x (i + 4) = digit u x (i + 5) :=
          (flip_eq_zero_iff u x (i + 4)).mp hf4zero
        have hneq : digit u x (i + 2) ≠ digit u x (i + 5) := by omega
        exact hnotE (mkExit 2 (by omega) (by simpa [Nat.add_assoc] using hneq))
      · have ha3 : 3 ≤ a := by omega
        have hf2one : flip u x (i + 2) = 1 := by
          have hh := hA 1 (by omega)
          simpa using hh
        have hf3one : flip u x (i + 3) = 1 := by
          have hh := hA 2 (by omega)
          simpa using hh
        have hd23ne : digit u x (i + 2) ≠ digit u x (i + 3) :=
          (flip_eq_one_iff u x (i + 2)).mp hf2one
        have hd34ne : digit u x (i + 3) ≠ digit u x (i + 4) :=
          (flip_eq_one_iff u x (i + 3)).mp hf3one
        have b1 := digit_le_one u x (i + 1)
        have b2 := digit_le_one u x (i + 2)
        have b3 := digit_le_one u x (i + 3)
        have b4 := digit_le_one u x (i + 4)
        have hneq : digit u x (i + 1) ≠ digit u x (i + 4) := by omega
        exact hnotE (mkExit 1 (by omega) (by simpa [Nat.add_assoc] using hneq))
  · rintro ⟨ha2, hm0⟩ hE
    have hr3 : r = i + 3 := by
      rw [hr_eq, ha2, hm0]
    have hf2one : flip u x (i + 2) = 1 := by
      have hh := hA 1 (by omega)
      simpa using hh
    have hf3zero : flip u x (i + 3) = 0 := by
      have hz := hr.1
      rwa [hr3] at hz
    have hf4one : flip u x (i + 4) = 1 := by
      have ho := hr.2
      rwa [hr3] at ho
    have hd23ne : digit u x (i + 2) ≠ digit u x (i + 3) :=
      (flip_eq_one_iff u x (i + 2)).mp hf2one
    have hd34 : digit u x (i + 3) = digit u x (i + 4) :=
      (flip_eq_zero_iff u x (i + 3)).mp hf3zero
    have hd45ne : digit u x (i + 4) ≠ digit u x (i + 5) :=
      (flip_eq_one_iff u x (i + 4)).mp hf4one
    have b0 := digit_le_one u x i
    have b1 := digit_le_one u x (i + 1)
    have b2 := digit_le_one u x (i + 2)
    have b3 := digit_le_one u x (i + 3)
    have b4 := digit_le_one u x (i + 4)
    have b5 := digit_le_one u x (i + 5)
    unfold ExitAt at hE
    rcases hE with ⟨_, _, ⟨q, hq, hne⟩⟩
    have hq3 : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    rcases hq3 with hq0 | hq1 | hq2
    · subst q
      have hne' : digit u x i ≠ digit u x (i + 3) := by simpa using hne
      exact hne' (by omega)
    · subst q
      have hne' : digit u x (i + 1) ≠ digit u x (i + 4) := by simpa using hne
      exact hne' (by omega)
    · subst q
      have hne' : digit u x (i + 2) ≠ digit u x (i + 5) := by simpa using hne
      exact hne' (by omega)

private theorem RP_progress {u x t : Nat} (hR : RP u x t) (hnotE : ¬ ExitAt u x t) :
    RP u x (t + 3) ∧ flip u x t = 0 ∧ flip u x (t + 1) = 1 ∧
      flip u x (t + 2) = 1 := by
  have hd_eq : digit u x t = digit u x (t + 1) := RP_digit_eq hR
  have hd_ne : digit u x (t + 1) ≠ digit u x (t + 2) := RP_digit_ne hR
  have htriple : ∀ r < 3, digit u x (t + r) = digit u x (t + 3 + r) := by
    intro r hr
    apply Classical.byContradiction
    intro hne
    apply hnotE
    unfold ExitAt
    exact ⟨hd_eq, hd_ne, ⟨r, hr, hne⟩⟩
  have h0 : digit u x t = digit u x (t + 3) := by simpa using htriple 0 (by omega)
  have h1 : digit u x (t + 1) = digit u x (t + 4) := by
    simpa using htriple 1 (by omega)
  have h2 : digit u x (t + 2) = digit u x (t + 5) := by
    simpa using htriple 2 (by omega)
  have hft2 : flip u x (t + 2) = 1 := by
    apply (flip_eq_one_iff u x (t + 2)).mpr
    rw [show (t + 2) + 1 = t + 3 by omega]
    omega
  have hft3 : flip u x (t + 3) = 0 := by
    apply (flip_eq_zero_iff u x (t + 3)).mpr
    rw [show (t + 3) + 1 = t + 4 by omega]
    omega
  have hft4 : flip u x (t + 4) = 1 := by
    apply (flip_eq_one_iff u x (t + 4)).mpr
    rw [show (t + 4) + 1 = t + 5 by omega]
    omega
  exact ⟨⟨hft3, hft4⟩, hR.1, hR.2, hft2⟩

private theorem RP_iter_to_exit {u x r j : Nat}
    (hrj : r ≤ j) (hr : RP u x r) (hj : RP u x j)
    (hnoE : ∀ t, r ≤ t → t < j → ¬ ExitAt u x t) :
    ∃ k, j = r + 3*k ∧
      ∀ n < k, flip u x (r + 3*n) = 0 ∧
        flip u x (r + 3*n + 1) = 1 ∧ flip u x (r + 3*n + 2) = 1 := by
  let K := (j - r) / 3
  have hdm := Nat.div_add_mod (j - r) 3
  have hKle : r + 3*K ≤ j := by
    dsimp only [K]
    omega
  have hiter : ∀ k, r + 3*k ≤ j →
      RP u x (r + 3*k) ∧
        ∀ n < k, flip u x (r + 3*n) = 0 ∧
          flip u x (r + 3*n + 1) = 1 ∧ flip u x (r + 3*n + 2) = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨by simpa using hr, ?_⟩
      intro n hn
      omega
    | succ k ih =>
      intro hle
      have hprev := ih (by omega)
      have htlt : r + 3*k < j := by omega
      have hprog := RP_progress hprev.1 (hnoE (r + 3*k) (by omega) htlt)
      constructor
      · have hidx : r + 3*(k + 1) = (r + 3*k) + 3 := by
          rw [Nat.mul_succ]
          omega
        rw [hidx]
        exact hprog.1
      · intro n hn
        have hcases : n < k ∨ n = k := by omega
        rcases hcases with hnk | rfl
        · exact hprev.2 n hnk
        · exact ⟨hprog.2.1, hprog.2.2.1, hprog.2.2.2⟩
  have hKeq : r + 3*K = j := by
    apply Classical.byContradiction
    intro hne
    have hlt : r + 3*K < j := by omega
    have hremlt : (j - r) % 3 < 3 := Nat.mod_lt (j - r) (by decide : 0 < 3)
    have hcases : j = (r + 3*K) + 1 ∨ j = (r + 3*K) + 2 := by
      dsimp only [K]
      omega
    have hprogK := (hiter K hKle).1
    have hprogT := RP_progress hprogK (hnoE (r + 3*K) (by omega) hlt)
    rcases hcases with hj1 | hj2
    · have h0 := hj.1
      rw [hj1] at h0
      have hnext : flip u x ((r + 3*K) + 1) = 1 := hprogT.2.2.1
      omega
    · have h0 := hj.1
      rw [hj2] at h0
      have hnext : flip u x ((r + 3*K) + 2) = 1 := hprogT.2.2.2
      omega
  have hmain := hiter K hKle
  exact ⟨K, hKeq.symm, hmain.2⟩

theorem adjacent_exit_shape {u x i j : Nat}
    (h : Adj (ExitAt u x) i j) :
    ∃ a m k, Shape u x i j a m k := by
  rcases h with ⟨hij, hiE, hjE, hnoE⟩
  have hiR : RP u x i := exitAt_imp_RP hiE
  have hjR : RP u x j := exitAt_imp_RP hjE
  have hex : ∃ d, 1 ≤ d ∧ d ≤ j - i ∧ RP u x (i + d) := by
    refine ⟨j - i, by omega, by omega, ?_⟩
    have hidx : i + (j - i) = j := by omega
    rw [hidx]
    exact hjR
  rcases exists_minimal_pos_le (P := fun d => RP u x (i + d)) (M := j - i) hex with
    ⟨d, hd1, hdM, hdRP, hdmin⟩
  let r := i + d
  have hir : i < r := by dsimp only [r]; omega
  have hrj : r ≤ j := by dsimp only [r]; omega
  have hrR : RP u x r := hdRP
  have hnoR : ∀ n, i < n → n < r → ¬ RP u x n := by
    intro n hin hnr hRPn
    let dd := n - i
    have hddpos : 1 ≤ dd := by dsimp only [dd]; omega
    have hddlt : dd < d := by dsimp only [dd, r] at hnr; dsimp only [dd]; omega
    have hddle : dd ≤ j - i := by omega
    have hidxn : i + dd = n := by dsimp only [dd]; omega
    exact hdmin dd hddpos hddlt (by rwa [hidxn])
  rcases adjacent_R_decomp hiR hrR hir hnoR with
    ⟨a, m, ha, hr_eq, hi_flip0, hA, hM⟩
  have hpairFalse : ¬ (a = 2 ∧ m = 0) := by
    intro hpair
    have hnotI := (adjacent_R_exit_iff (u := u) (x := x) (i := i) (r := r)
      (a := a) (m := m) ha hr_eq hiR hA hM hrR).mpr hpair
    exact hnotI hiE
  by_cases hrjEq : r = j
  · refine ⟨a, m, 0, ha, hpairFalse, ?_, hi_flip0, hA, hM, ?_⟩
    · rw [← hrjEq]
      exact hr_eq
    · intro n hn
      omega
  · have hrltj : r < j := by omega
    have hnoE2 : ∀ t, r ≤ t → t < j → ¬ ExitAt u x t := by
      intro t hrt htj
      exact hnoE t (by omega) htj
    rcases RP_iter_to_exit hrj hrR hjR hnoE2 with ⟨k, hj_eq, hkflips⟩
    refine ⟨a, m, k, ha, hpairFalse, ?_, hi_flip0, hA, hM, ?_⟩
    · rw [hj_eq, hr_eq]
    · intro n hn
      dsimp only
      have hidx : i + 1 + a + m + 3*n = r + 3*n := by
        rw [hr_eq]
      rw [hidx]
      exact hkflips n hn

/-! ## P0-B: common integer coordinates -/

def y (u x i : Nat) : Nat :=
  if digit u x i = 0 then run u x i else u + i + 2 - run u x i

private theorem digit_zero_bound {u x i : Nat} (h : digit u x i = 0) :
    2 * run u x i < u + i + 1 := by
  unfold digit bit at h
  by_cases hlt : 2 * run u x i < u + i + 1
  · exact hlt
  · simp [hlt] at h

private theorem digit_one_bound {u x i : Nat} (h : digit u x i = 1) :
    u + i + 1 ≤ 2 * run u x i := by
  unfold digit bit at h
  by_cases hlt : 2 * run u x i < u + i + 1
  · simp [hlt] at h
  · omega

private theorem digit_eq_zero_of_lt {u x i : Nat}
    (h : 2 * run u x i < u + i + 1) : digit u x i = 0 := by
  unfold digit bit
  simp [h]

private theorem digit_eq_one_of_le {u x i : Nat}
    (h : u + i + 1 ≤ 2 * run u x i) : digit u x i = 1 := by
  unfold digit bit
  have hnot : ¬ 2 * run u x i < u + i + 1 := by omega
  simp [hnot]

private theorem run_digit_step {u x i : Nat} (hx : x ≤ u) :
    run u x (i + 1) = 2 * run u x i - digit u x i * (u + i + 1) := by
  have hz := run_le_layer hx i
  have hb := RumorH1.Bits.step (u + i) (run u x i) hz
  have hrun : run u x (i + 1) = run (u + i) (run u x i) 1 := run_add u x i 1
  rw [hrun, run_one, ← hb.2]
  rfl

private theorem run_next_of_digit_zero {u x i : Nat} (h : digit u x i = 0)
    (hx : x ≤ u) : run u x (i + 1) = 2 * run u x i := by
  rw [run_digit_step hx, h]
  simp

private theorem run_next_of_digit_one {u x i : Nat} (h : digit u x i = 1)
    (hx : x ≤ u) : run u x (i + 1) = 2 * run u x i - (u + i + 1) := by
  rw [run_digit_step hx, h]
  simp

private theorem y_eq_zero {u x i : Nat} (h : digit u x i = 0) :
    y u x i = run u x i := by
  simp [y, h]

private theorem y_eq_one {u x i : Nat} (h : digit u x i = 1) :
    y u x i = u + i + 2 - run u x i := by
  simp [y, h]

theorem y_step {u x i : Nat} (hx : x ≤ u) :
    (flip u x i = 0 → y u x (i + 1) = 2 * y u x i) ∧
    (flip u x i = 1 → y u x (i + 1) + 2 * y u x i = u + i + 3) := by
  constructor
  · intro hf0
    have hbeq : digit u x i = digit u x (i + 1) :=
      (flip_eq_zero_iff u x i).mp hf0
    rcases digit_binary u x i with h0 | h1
    · have hn0 : digit u x (i + 1) = 0 := by omega
      rw [y_eq_zero hn0, y_eq_zero h0, run_next_of_digit_zero h0 hx]
    · have hn1 : digit u x (i + 1) = 1 := by omega
      rw [y_eq_one hn1, y_eq_one h1, run_next_of_digit_one h1 hx]
      have hzle := run_le_layer hx i
      have hge := digit_one_bound h1
      omega
  · intro hf1
    have hbne : digit u x i ≠ digit u x (i + 1) :=
      (flip_eq_one_iff u x i).mp hf1
    rcases digit_binary u x i with h0 | h1
    · have hn1 : digit u x (i + 1) = 1 := by
        have hb := digit_binary u x (i + 1)
        omega
      rw [y_eq_one hn1, y_eq_zero h0, run_next_of_digit_zero h0 hx]
      have hlt := digit_zero_bound h0
      omega
    · have hn0 : digit u x (i + 1) = 0 := by
        have hb := digit_binary u x (i + 1)
        omega
      rw [y_eq_zero hn0, y_eq_one h1, run_next_of_digit_one h1 hx]
      have hzle := run_le_layer hx i
      have hge := digit_one_bound h1
      omega

theorem flip_iff {u x i : Nat} (hx : x ≤ u) :
    flip u x i = 1 ↔
      (digit u x i = 0 ∧ u + i + 2 ≤ 4 * y u x i) ∨
      (digit u x i = 1 ∧ u + i + 4 < 4 * y u x i) := by
  constructor
  · intro hf1
    have hne : digit u x i ≠ digit u x (i + 1) :=
      (flip_eq_one_iff u x i).mp hf1
    rcases digit_binary u x i with h0 | h1
    · left
      refine ⟨h0, ?_⟩
      have hn1 : digit u x (i + 1) = 1 := by
        have hb := digit_binary u x (i + 1)
        omega
      have hbnext := digit_one_bound hn1
      rw [run_next_of_digit_zero h0 hx] at hbnext
      rw [y_eq_zero h0]
      omega
    · right
      refine ⟨h1, ?_⟩
      have hn0 : digit u x (i + 1) = 0 := by
        have hb := digit_binary u x (i + 1)
        omega
      have hbnext := digit_zero_bound hn0
      rw [run_next_of_digit_one h1 hx] at hbnext
      have hge := digit_one_bound h1
      have hzle := run_le_layer hx i
      rw [y_eq_one h1]
      omega
  · rintro (⟨h0, hbound⟩ | ⟨h1, hbound⟩)
    · have hbnext1 : digit u x (i + 1) = 1 := by
        apply digit_eq_one_of_le
        rw [y_eq_zero h0] at hbound
        rw [run_next_of_digit_zero h0 hx]
        omega
      have hne : digit u x i ≠ digit u x (i + 1) := by
        rw [h0, hbnext1]
        decide
      exact (flip_eq_one_iff u x i).mpr hne
    · have hbnext0 : digit u x (i + 1) = 0 := by
        apply digit_eq_zero_of_lt
        rw [run_next_of_digit_one h1 hx]
        rw [y_eq_one h1] at hbound
        have hge := digit_one_bound h1
        have hzle := run_le_layer hx i
        omega
      have hne : digit u x i ≠ digit u x (i + 1) := by
        rw [h1, hbnext0]
        decide
      exact (flip_eq_one_iff u x i).mpr hne

/-! ## P0-C: next exit on a fixed non-terminating orbit -/

theorem exists_next_exit {u x i : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hnotDies : ¬ Dies u x)
    (hi : ExitAt u x i) :
    ∃ j, Adj (ExitAt u x) i j ∧ ∃ a m k, Shape u x i j a m k := by
  have hiff := dies_iff_eventually_no_exit (u := u) (x := x) hx hxu
  have hnotEvent : ¬ ∃ s, ∀ j, s ≤ j → ¬ ExitAt u x j := by
    intro hs
    exact hnotDies (hiff.mpr hs)
  have hex : ∃ j, i + 1 ≤ j ∧ ExitAt u x j := by
    apply Classical.byContradiction
    intro hno
    apply hnotEvent
    refine ⟨i + 1, ?_⟩
    intro j hj hjE
    exact hno ⟨j, hj, hjE⟩
  rcases hex with ⟨j0, hj0ge, hj0E⟩
  have hexd : ∃ d, 1 ≤ d ∧ d ≤ j0 - i ∧ ExitAt u x (i + d) := by
    refine ⟨j0 - i, by omega, by omega, ?_⟩
    have hidx : i + (j0 - i) = j0 := by omega
    rwa [hidx]
  rcases exists_minimal_pos_le
      (P := fun d => ExitAt u x (i + d)) (M := j0 - i) hexd with
    ⟨d, hd1, hdM, hdE, hdmin⟩
  let j := i + d
  have hij : i < j := by dsimp only [j]; omega
  have hno : ∀ n, i < n → n < j → ¬ ExitAt u x n := by
    intro n hin hnj hnE
    let dd := n - i
    have hddpos : 1 ≤ dd := by dsimp only [dd]; omega
    have hddlt : dd < d := by dsimp only [dd, j] at hnj; dsimp only [dd]; omega
    have hddle : dd ≤ j0 - i := by omega
    have hidxn : i + dd = n := by dsimp only [dd]; omega
    exact hdmin dd hddpos hddlt (by rwa [hidxn])
  have hadj : Adj (ExitAt u x) i j := ⟨hij, hi, hdE, hno⟩
  exact ⟨j, hadj, adjacent_exit_shape (u := u) (x := x) (i := i) (j := j) hadj⟩

theorem exists_next_exit_bound {u x i h : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hnotDies : ¬ Dies u x)
    (hi : ExitAt u x i) (hh : 1 ≤ h)
    (hb : u + (i + 1) + 3*h + 7 ≤ 2^h) :
    ∃ j, Adj (ExitAt u x) i j ∧
      (∃ a m k, Shape u x i j a m k) ∧ j ≤ i + (3*h + 7) := by
  have hout := zero_or_exit_from (u := u) (x := x) (s := i + 1) (h := h)
    hx hxu hh hb
  rcases hout with hzero | hex
  · exact False.elim (hnotDies ⟨i + 1 + (2*h + 3), hzero⟩)
  · rcases hex with ⟨k, hkle, hkE⟩
    let j0 := i + 1 + k
    have hj0ge : i + 1 ≤ j0 := by dsimp only [j0]; omega
    have hj0E : ExitAt u x j0 := hkE
    have hj0bound : j0 ≤ i + (3*h + 7) := by dsimp only [j0]; omega
    have hexd : ∃ d, 1 ≤ d ∧ d ≤ j0 - i ∧ ExitAt u x (i + d) := by
      refine ⟨j0 - i, by omega, by omega, ?_⟩
      have hidx : i + (j0 - i) = j0 := by omega
      rwa [hidx]
    rcases exists_minimal_pos_le
        (P := fun d => ExitAt u x (i + d)) (M := j0 - i) hexd with
      ⟨d, hd1, hdM, hdE, hdmin⟩
    let j := i + d
    have hij : i < j := by dsimp only [j]; omega
    have hjbound : j ≤ i + (3*h + 7) := by dsimp only [j]; omega
    have hno : ∀ n, i < n → n < j → ¬ ExitAt u x n := by
      intro n hin hnj hnE
      let dd := n - i
      have hddpos : 1 ≤ dd := by dsimp only [dd]; omega
      have hddlt : dd < d := by dsimp only [dd, j] at hnj; dsimp only [dd]; omega
      have hddle : dd ≤ j0 - i := by omega
      have hidxn : i + dd = n := by dsimp only [dd]; omega
      exact hdmin dd hddpos hddlt (by rwa [hidxn])
    have hadj : Adj (ExitAt u x) i j := ⟨hij, hi, hdE, hno⟩
    exact ⟨j, hadj, adjacent_exit_shape (u := u) (x := x) (i := i) (j := j) hadj,
      hjbound⟩

/-! ## P1: closed forms for the three runs in a Shape -/

def J (u x n : Nat) : Int :=
  9 * (y u x n : Int) - 3 * ((u + n : Nat) : Int) - 8

def K (u x n : Nat) : Int :=
  49 * (y u x n : Int) - 7 * ((u + n : Nat) : Int) - 24

private theorem J_step_one {u x n : Nat} (hx : x ≤ u)
    (hf : flip u x n = 1) :
    J u x (n + 1) = -2 * J u x n := by
  have hy := (y_step hx).2 hf
  unfold J
  omega

private theorem y_run_zero {u x start m : Nat} (hx : x ≤ u)
    (hzero : ∀ n < m, flip u x (start + n) = 0) :
    y u x (start + m) = 2 ^ m * y u x start := by
  induction m generalizing start with
  | zero => simp
  | succ m ih =>
    have hf0 : flip u x start = 0 := hzero 0 (by omega)
    have hy1 : y u x (start + 1) = 2 * y u x start := (y_step hx).1 hf0
    have hrest : ∀ n < m, flip u x ((start + 1) + n) = 0 := by
      intro n hn
      have hh := hzero (n + 1) (by omega)
      have hidx : (start + 1) + n = start + (n + 1) := by omega
      rw [hidx]
      exact hh
    have hih := ih (start := start + 1) hrest
    have hstart : start + (m + 1) = (start + 1) + m := by omega
    rw [hstart, hih, hy1, Nat.pow_succ]
    rw [Nat.mul_assoc]

private theorem J_run_one {u x start a : Nat} (hx : x ≤ u)
    (hone : ∀ n < a, flip u x (start + n) = 1) :
    J u x (start + a) = (-2 : Int) ^ a * J u x start := by
  induction a generalizing start with
  | zero => simp [J]
  | succ a ih =>
    have hf0 : flip u x start = 1 := hone 0 (by omega)
    have hrest : ∀ n < a, flip u x ((start + 1) + n) = 1 := by
      intro n hn
      have hh := hone (n + 1) (by omega)
      have hidx : (start + 1) + n = start + (n + 1) := by omega
      rw [hidx]
      exact hh
    have hih := ih (start := start + 1) hrest
    have hstep := J_step_one hx hf0
    have hstart : start + (a + 1) = (start + 1) + a := by omega
    rw [hstart, hih, hstep, Int.pow_succ]
    grind

private theorem K_step_triplet {u x v : Nat} (hx : x ≤ u)
    (h0 : flip u x v = 0) (h1 : flip u x (v + 1) = 1)
    (h2 : flip u x (v + 2) = 1) :
    K u x (v + 3) = 8 * K u x v := by
  have hy0 := (y_step hx).1 h0
  have hy1raw := (y_step hx).2 h1
  have hy2raw := (y_step hx).2 h2
  have hy1 : y u x (v + 2) + 2 * y u x (v + 1) = u + v + 4 := by
    simpa [show (v + 1) + 1 = v + 2 by omega,
      show u + (v + 1) + 3 = u + v + 4 by omega] using hy1raw
  have hy2 : y u x (v + 3) + 2 * y u x (v + 2) = u + v + 5 := by
    simpa [show (v + 2) + 1 = v + 3 by omega,
      show u + (v + 2) + 3 = u + v + 5 by omega] using hy2raw
  unfold K
  omega

private theorem K_run_blocks {u x start k : Nat} (hx : x ≤ u)
    (ht : ∀ n < k, flip u x (start + 3*n) = 0 ∧
      flip u x (start + 3*n + 1) = 1 ∧ flip u x (start + 3*n + 2) = 1) :
    K u x (start + 3*k) = 8 ^ k * K u x start := by
  induction k generalizing start with
  | zero => simp
  | succ k ih =>
    have ht0 := ht 0 (by omega)
    have hstep := K_step_triplet (u := u) (x := x) (v := start) hx
      ht0.1 ht0.2.1 ht0.2.2
    have hrest : ∀ n < k, flip u x ((start + 3) + 3*n) = 0 ∧
        flip u x ((start + 3) + 3*n + 1) = 1 ∧
        flip u x ((start + 3) + 3*n + 2) = 1 := by
      intro n hn
      have hh := ht (n + 1) (by omega)
      have hidx : (start + 3) + 3*n = start + 3*(n + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [hidx]
      exact hh
    have hih := ih (start := start + 3) hrest
    have htarget : start + 3*(k + 1) = (start + 3) + 3*k := by
      rw [Nat.mul_succ]
      omega
    rw [htarget, hih, hstep, Int.pow_succ]
    rw [Int.mul_assoc]

theorem shape_closed_forms {u x i j a m k : Nat}
    (hxu : x ≤ u) (hs : Shape u x i j a m k) :
    let s := i + 1 + a
    let r := s + m
    y u x (i + 1) = 2 * y u x i ∧
    J u x s = (-2 : Int) ^ a * J u x (i + 1) ∧
    y u x r = 2 ^ m * y u x s ∧
    K u x j = 8 ^ k * K u x r := by
  dsimp only [Shape] at hs
  rcases hs with ⟨ha, _, hj_eq, hfi, hA, hM, hT⟩
  have hy1 : y u x (i + 1) = 2 * y u x i := (y_step hxu).1 hfi
  have hJ : J (u) (x) (i + 1 + a) =
      (-2 : Int) ^ a * J u x (i + 1) := by
    exact J_run_one hxu hA
  have hY : y u x (i + 1 + a + m) =
      2 ^ m * y u x (i + 1 + a) := by
    exact y_run_zero hxu hM
  have hK : K u x j =
      8 ^ k * K u x (i + 1 + a + m) := by
    rw [hj_eq]
    apply K_run_blocks hxu
    intro n hn
    have hh := hT n hn
    exact hh
  refine ⟨hy1, ?_, ?_, ?_⟩
  · simpa using hJ
  · simpa [Nat.add_assoc] using hY
  · simpa [Nat.add_assoc] using hK

end RumorH1.ExitTransition
