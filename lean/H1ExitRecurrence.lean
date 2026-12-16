import H1SecondDiff

/-!
# A177356 H1 — round 16: exit-event recurrence

This file turns the all-lag absence-of-mismatch consequence of
`universal_lag_bound` into the exit-event alternatives `zero_or_exit`,
`zero_or_exit_from`, and `dies_iff_eventually_no_exit`.
-/
namespace RumorH1.ExitRecurrence
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.MatchBounds RumorH1.SecondDiff

def digit (u x i : Nat) : Nat := bit (u + i) (run u x i)

def ExitAt (u x i : Nat) : Prop :=
  digit u x i = digit u x (i + 1) ∧
  digit u x (i + 1) ≠ digit u x (i + 2) ∧
  ∃ r < 3, digit u x (i + r) ≠ digit u x (i + 3 + r)

private theorem digit_zero_or_one (u x i : Nat) :
    digit u x i = 0 ∨ digit u x i = 1 := by
  unfold digit bit
  split <;> simp

private theorem digit_restart (u x s i : Nat) :
    digit (u + s) (run u x s) i = digit u x (s + i) := by
  unfold digit
  rw [show u + s + i = u + (s + i) by omega]
  exact congrArg (fun z => bit (u + (s + i)) z) (run_add u x s i).symm

private theorem exitAt_restart_iff (u x s i : Nat) :
    ExitAt (u + s) (run u x s) i ↔ ExitAt u x (s + i) := by
  have hdr : ∀ k, digit (u + s) (run u x s) k = digit u x (s + k) :=
    fun k => digit_restart u x s k
  have hthird :
      (∃ r < 3, digit (u + s) (run u x s) (i + r) ≠
          digit (u + s) (run u x s) (i + 3 + r)) ↔
      (∃ r < 3, digit u x (s + i + r) ≠ digit u x (s + i + 3 + r)) := by
    constructor
    · rintro ⟨r, hr, hne⟩
      refine ⟨r, hr, ?_⟩
      rw [hdr (i + r), hdr (i + 3 + r)] at hne
      simpa [Nat.add_assoc] using hne
    · rintro ⟨r, hr, hne⟩
      refine ⟨r, hr, ?_⟩
      rw [hdr (i + r), hdr (i + 3 + r)]
      simpa [Nat.add_assoc] using hne
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, hthird.mp h3⟩
    · have h1' : digit u x (s + i) = digit u x (s + (i + 1)) := by
        rw [← hdr i, ← hdr (i + 1)]
        exact h1
      simpa [Nat.add_assoc] using h1'
    · have h2' : digit u x (s + (i + 1)) ≠ digit u x (s + (i + 2)) := by
        rw [← hdr (i + 1), ← hdr (i + 2)]
        exact h2
      simpa [Nat.add_assoc] using h2'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, hthird.mpr h3⟩
    · rw [hdr i, hdr (i + 1)]
      simpa [Nat.add_assoc] using h1
    ·
      rw [hdr (i + 1), hdr (i + 2)]
      simpa [Nat.add_assoc] using h2

/-- Pointwise equality of quotient digits on a length-`L` window is equality
of the corresponding `bits` words. -/
private theorem bits_eq_of_digit_eq {t x y p L : Nat}
    (h : ∀ i < L, bit (t + i) (run t x i) = bit ((t + p) + i) (run (t + p) y i)) :
    bits t x L = bits (t + p) y L := by
  induction L generalizing t x y with
  | zero => rfl
  | succ L ih =>
    have h0 : bit t x = bit (t + p) y := by
      have hh := h 0 (by omega)
      simpa [run] using hh
    have htail : ∀ i < L,
        bit ((t + 1) + i) (run (t + 1) (run t x 1) i) =
          bit (((t + p) + 1) + i) (run ((t + p) + 1) (run (t + p) y 1) i) := by
      intro i hi
      have hh := h (i + 1) (by omega)
      have h1 : t + (i + 1) = (t + 1) + i := by omega
      have h2 : (t + p) + (i + 1) = ((t + p) + 1) + i := by omega
      have hr1 : run t x (i + 1) = run (t + 1) (run t x 1) i := by
        have hr := run_add t x 1 i
        rw [show 1 + i = i + 1 by omega] at hr
        exact hr
      have hr2 : run (t + p) y (i + 1) =
          run ((t + p) + 1) (run (t + p) y 1) i := by
        have hr := run_add (t + p) y 1 i
        rw [show 1 + i = i + 1 by omega] at hr
        exact hr
      rw [h1, h2, hr1, hr2] at hh
      exact hh
    have hshift : (t + 1) + p = (t + p) + 1 := by omega
    have htail' : ∀ i < L,
        bit ((t + 1) + i) (run (t + 1) (run t x 1) i) =
          bit (((t + 1) + p) + i) (run ((t + 1) + p) (run (t + p) y 1) i) := by
      intro i hi
      have hh := htail i hi
      simpa [hshift] using hh
    have hb := ih (t := t + 1) (x := run t x 1) (y := run (t + p) y 1) htail'
    have hb' : bits (t + 1) (run t x 1) L =
        bits ((t + p) + 1) (run (t + p) y 1) L := by
      simpa [hshift] using hb
    calc bits t x (L + 1) = bit t x :: bits (t + 1) (run t x 1) L := rfl
      _ = bit (t + p) y :: bits ((t + p) + 1) (run (t + p) y 1) L := by
        rw [h0, hb']
      _ = bits (t + p) y (L + 1) := rfl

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

/-- **Mismatch lemma.** From a positive state at position `a`, for any
`p ≥ 1` and `h ≥ 1` with `u+a+(h+p+1) ≤ 2^h`, the quotient digit cannot
agree with the digit `p` places later on all of `0 .. h+p`. -/
theorem mismatch_exists {u x a p h : Nat}
    (hxu : x ≤ u) (hpos : 0 < run u x a) (hp : 1 ≤ p) (hh : 1 ≤ h)
    (hbound : u + a + (h + p + 1) ≤ 2 ^ h) :
    ∃ i < h + p + 1, digit u x (a + i) ≠ digit u x (a + p + i) := by
  apply Classical.byContradiction
  intro hno
  have halleq : ∀ i < h + p + 1,
      digit u x (a + i) = digit u x (a + p + i) := by
    intro i hi
    apply Classical.byContradiction
    intro hne
    exact hno ⟨i, hi, hne⟩
  let U := u + a
  let xa := run u x a
  let L := h + p + 1
  let ya := run U xa p
  have hUeq : U = u + a := rfl
  have hxa_eq : xa = run u x a := rfl
  have hya_eq : ya = run u x (a + p) := by
    dsimp only [ya, U, xa]
    exact (run_add u x a p).symm
  have hpoint : ∀ i < L,
      bit (U + i) (run U xa i) = bit ((U + p) + i) (run (U + p) ya i) := by
    intro i hi
    have hd1 : bit (U + i) (run U xa i) = digit u x (a + i) := by
      dsimp only [digit]
      rw [show U + i = u + (a + i) by dsimp only [U]; omega]
      exact congrArg (fun z => bit (u + (a + i)) z) (run_add u x a i).symm
    have hU2 : U + p = u + (a + p) := by dsimp only [U]; omega
    have hstate2 : run (U + p) ya i = run u x (a + p + i) := by
      rw [hU2, hya_eq]
      exact (run_add u x (a + p) i).symm
    have hd2 : bit ((U + p) + i) (run (U + p) ya i) =
        digit u x (a + p + i) := by
      dsimp only [digit]
      rw [show U + p + i = u + (a + p + i) by dsimp only [U]; omega, hstate2]
    rw [hd1, hd2]
    exact halleq i hi
  have hbits := bits_eq_of_digit_eq (t := U) (x := xa) (y := ya) (p := p)
    (L := L) hpoint
  have hlag := universal_lag_bound (u := U) (x := xa) (p := p) (L := L)
    (h1 := h) (by omega) (run_le_layer hxu a) hp hbits hh (by
      dsimp only [U, L]
      simpa [Nat.add_assoc] using hbound)
  dsimp only [L] at hlag
  omega

theorem zero_or_exit {u x h : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hh : 1 ≤ h)
    (hb : u + 3*h + 7 ≤ 2^h) :
    run u x (2*h+3) = 0 ∨ ∃ i ≤ 3*h+6, ExitAt u x i := by
  by_cases hz : run u x (2*h+3) = 0
  · exact Or.inl hz
  · right
    let b : Nat → Nat := digit u x
    have hb01 : ∀ k, b k = 0 ∨ b k = 1 := by
      intro k
      dsimp only [b]
      exact digit_zero_or_one u x k
    have hpos_le : ∀ a, a ≤ 2*h+3 → 0 < run u x a := by
      intro a ha
      apply Nat.pos_of_ne_zero
      intro hza
      have hsum : 2*h+3 = a + (2*h+3 - a) := by omega
      have hzend : run u x (2*h+3) = 0 := by
        rw [hsum]
        exact zero_stays u x a (2*h+3 - a) hza
      exact hz hzend

    -- First mismatch: p = 2.
    have hx0 : 0 < x := Nat.lt_of_lt_of_le (by decide : 0 < 1) hx
    have hpos0 : 0 < run u x 0 := by simpa [run] using hx0
    have hm1 := mismatch_exists (u := u) (x := x) (a := 0) (p := 2) (h := h)
      hxu hpos0 (by omega) hh (by omega)
    rcases hm1 with ⟨i, hi_lt, hi_ne_db⟩
    have hi_le : i ≤ h + 2 := by omega
    have hi_ne : b i ≠ b (i + 2) := by
      dsimp only [b]
      have hhne := hi_ne_db
      rw [show 0 + i = i by omega, show 0 + 2 + i = i + 2 by omega] at hhne
      exact hhne
    have hmid : b i = b (i + 1) ∨ b (i + 1) = b (i + 2) := by
      rcases hb01 i with h0 | h0 <;>
        rcases hb01 (i + 1) with h1 | h1 <;>
          rcases hb01 (i + 2) with h2 | h2 <;> omega
    have hr_ex : ∃ r, r ≤ h + 3 ∧ b r = b (r + 1) := by
      rcases hmid with hbit | hbit
      · exact ⟨i, by omega, hbit⟩
      · exact ⟨i + 1, by omega, hbit⟩
    rcases hr_ex with ⟨r, hr_le, hr_eq⟩
    have hpos_r : 0 < run u x r := hpos_le r (by omega)

    -- Second mismatch: p = 1, starting at the first equal adjacent pair.
    have hm2 := mismatch_exists (u := u) (x := x) (a := r) (p := 1) (h := h)
      hxu hpos_r (by omega) hh (by omega)
    rcases hm2 with ⟨i1, hi1_lt, hi1_ne_db⟩
    have hi1_le : i1 ≤ h + 1 := by omega
    have hP1 : b (r + i1) ≠ b (r + i1 + 1) := by
      dsimp only [b]
      have hhne := hi1_ne_db
      rw [show r + 1 + i1 = r + i1 + 1 by omega] at hhne
      exact hhne
    have hi1_pos : 1 ≤ i1 := by
      apply Nat.pos_of_ne_zero
      intro hi10
      subst i1
      have hbad : b r ≠ b (r + 1) := by simpa using hP1
      exact hbad hr_eq
    have hmin_ex := exists_minimal_pos_le
      (P := fun l => b (r + l) ≠ b (r + l + 1)) (M := h + 1)
      ⟨i1, hi1_pos, by omega, hP1⟩
    rcases hmin_ex with ⟨ell, hell_pos, hell_le, hell_ne, hell_min⟩
    let j := r + ell - 1
    have hj_le : j ≤ 2*h + 3 := by
      dsimp only [j]
      omega
    have hj_eq : b j = b (j + 1) := by
      by_cases hell_one : ell = 1
      · have hj_r : j = r := by dsimp only [j]; omega
        rw [hj_r]
        exact hr_eq
      · have hell_ge2 : 2 ≤ ell := by omega
        have htpos : 1 ≤ ell - 1 := by omega
        have htlt : ell - 1 < ell := by omega
        have hnot := hell_min (ell - 1) htpos htlt
        have heq_t : b (r + (ell - 1)) = b (r + (ell - 1) + 1) := by
          apply Classical.byContradiction
          intro hne
          exact hnot hne
        have hj1 : j = r + (ell - 1) := by dsimp only [j]; omega
        rw [hj1]
        exact heq_t
    have hj_ne : b (j + 1) ≠ b (j + 2) := by
      have h1 : j + 1 = r + ell := by dsimp only [j]; omega
      have h2 : j + 2 = r + ell + 1 := by dsimp only [j]; omega
      rw [h1, h2]
      exact hell_ne

    -- Third mismatch: p = 3, starting at j.
    have hm3 := mismatch_exists (u := u) (x := x) (a := j) (p := 3) (h := h)
      hxu (hpos_le j hj_le) (by omega) hh (by omega)
    rcases hm3 with ⟨d0, hd0_lt, hd0_ne_db⟩
    have hd0_le : d0 ≤ h + 3 := by omega
    have hP0_witness : b (j + d0) ≠ b (j + d0 + 3) := by
      dsimp only [b]
      have hhne := hd0_ne_db
      rw [show j + 3 + d0 = j + d0 + 3 by omega] at hhne
      exact hhne
    by_cases hP0 : b j ≠ b (j + 3)
    · refine ⟨j, by omega, ?_⟩
      unfold ExitAt
      change b j = b (j + 1) ∧ b (j + 1) ≠ b (j + 2) ∧
        ∃ r, r < 3 ∧ b (j + r) ≠ b (j + 3 + r)
      exact ⟨hj_eq, hj_ne, ⟨0, by omega, by simpa using hP0⟩⟩
    · have hP0eq : b j = b (j + 3) := by
        apply Classical.byContradiction
        intro hne
        exact hP0 hne
      have hd0_pos : 1 ≤ d0 := by
        apply Nat.pos_of_ne_zero
        intro hz0
        subst d0
        have hbad : b j ≠ b (j + 3) := by simpa using hP0_witness
        exact hP0 hbad
      have hmin_ex2 := exists_minimal_pos_le
        (P := fun d => b (j + d) ≠ b (j + d + 3)) (M := h + 3)
        ⟨d0, hd0_pos, hd0_le, hP0_witness⟩
      rcases hmin_ex2 with ⟨d, hdpos, hd_le, hd_ne, hd_min⟩
      let N := d / 3
      let v := d % 3
      have hddec : 3 * N + v = d := by
        dsimp only [N, v]
        exact Nat.div_add_mod d 3
      have hvlt : v < 3 := by
        dsimp only [v]
        exact Nat.mod_lt d (by decide : 0 < 3)
      have heq_at : ∀ t, t < d → b (j + t) = b (j + t + 3) := by
        intro t ht
        by_cases ht0 : t = 0
        · subst t
          simpa using hP0eq
        · have htpos : 1 ≤ t := by omega
          apply Classical.byContradiction
          intro hne
          exact hd_min t htpos ht hne
      have hstep_v : ∀ a, a < N →
          b (j + 3*a) = b (j + 3*a + 3) ∧
          b (j + 3*a + 1) = b (j + 3*a + 4) ∧
          b (j + 3*a + 2) = b (j + 3*a + 5) := by
        intro a ha
        have h3a_le : 3 * (a + 1) ≤ 3 * N :=
          Nat.mul_le_mul_left 3 (by omega)
        have ht0 : 3*a < d := by omega
        have ht1 : 3*a + 1 < d := by omega
        have ht2 : 3*a + 2 < d := by omega
        refine ⟨?_, ?_, ?_⟩
        · simpa [Nat.add_assoc] using heq_at (3*a) ht0
        · simpa [Nat.add_assoc] using heq_at (3*a + 1) ht1
        · simpa [Nat.add_assoc] using heq_at (3*a + 2) ht2
      have hV : ∀ n, n ≤ N →
          b (j + 3*n) = b j ∧
          b (j + 3*n + 1) = b (j + 1) ∧
          b (j + 3*n + 2) = b (j + 2) := by
        intro n
        induction n with
        | zero =>
          intro _
          simp
        | succ n ih =>
          intro hn
          have hnN : n < N := by omega
          have hprev := ih (by omega)
          have hs := hstep_v n hnN
          have hmul : 3 * (n + 1) = 3*n + 3 := Nat.mul_succ 3 n
          rw [hmul]
          refine ⟨?_, ?_, ?_⟩
          · rw [← Nat.add_assoc]
            exact hs.1.symm.trans hprev.1
          · rw [show j + (3*n + 3) + 1 = j + 3*n + 4 by omega]
            exact hs.2.1.symm.trans hprev.2.1
          · rw [show j + (3*n + 3) + 2 = j + 3*n + 5 by omega]
            exact hs.2.2.symm.trans hprev.2.2
      let k := j + 3*N
      have hk_le : k ≤ 3*h + 6 := by
        dsimp only [k]
        omega
      have hV_N := hV N (Nat.le_refl N)
      have hk_eq : b k = b (k + 1) := by
        have h1 : k = j + 3*N := rfl
        have h2 : k + 1 = j + 3*N + 1 := by dsimp only [k]
        rw [h1, h2, hV_N.1, hV_N.2.1]
        exact hj_eq
      have hk_ne : b (k + 1) ≠ b (k + 2) := by
        have h1 : k + 1 = j + 3*N + 1 := by dsimp only [k]
        have h2 : k + 2 = j + 3*N + 2 := by dsimp only [k]
        rw [h1, h2, hV_N.2.1, hV_N.2.2]
        exact hj_ne
      have hk_third : b (k + v) ≠ b (k + 3 + v) := by
        have h1 : k + v = j + d := by dsimp only [k]; omega
        have h2 : k + 3 + v = j + d + 3 := by dsimp only [k]; omega
        rw [h1, h2]
        exact hd_ne
      refine ⟨k, hk_le, ?_⟩
      unfold ExitAt
      change b k = b (k + 1) ∧ b (k + 1) ≠ b (k + 2) ∧
        ∃ r, r < 3 ∧ b (k + r) ≠ b (k + 3 + r)
      exact ⟨hk_eq, hk_ne, ⟨v, hvlt, hk_third⟩⟩

theorem zero_or_exit_from {u x s h : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) (hh : 1 ≤ h)
    (hb : u + s + 3*h + 7 ≤ 2^h) :
    run u x (s + (2*h+3)) = 0 ∨
    ∃ i ≤ 3*h+6, ExitAt u x (s + i) := by
  have _ : 1 ≤ x := hx
  by_cases hzs : run u x s = 0
  · exact Or.inl (zero_stays u x s (2*h + 3) hzs)
  · have hpos_s : 0 < run u x s := Nat.pos_of_ne_zero hzs
    have hle_s : run u x s ≤ u + s := run_le_layer hxu s
    have hout := zero_or_exit (u := u + s) (x := run u x s) (h := h)
      hpos_s hle_s hh (by omega)
    rcases hout with hzfinal | hexist
    · exact Or.inl (by
        rw [run_add u x s (2*h + 3)]
        exact hzfinal)
    · rcases hexist with ⟨i, hi, hiExit⟩
      exact Or.inr ⟨i, hi, (exitAt_restart_iff u x s i).mp hiExit⟩

theorem dies_iff_eventually_no_exit {u x : Nat}
    (hx : 1 ≤ x) (hxu : x ≤ u) :
    Dies u x ↔ ∃ s, ∀ j, s ≤ j → ¬ ExitAt u x j := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    intro j hj hexit
    have hzj : run u x j = 0 := zero_at_of_dies_of_le ht hj
    have hzj1 : run u x (j + 1) = 0 := zero_at_of_dies_of_le ht (by omega)
    have hzj2 : run u x (j + 2) = 0 := zero_at_of_dies_of_le ht (by omega)
    have hd1 : digit u x (j + 1) = 0 := by
      unfold digit
      rw [hzj1]
      simp [bit]
    have hd2 : digit u x (j + 2) = 0 := by
      unfold digit
      rw [hzj2]
      simp [bit]
    unfold ExitAt at hexit
    rcases hexit with ⟨_, hne, _⟩
    rw [hd1, hd2] at hne
    exact hne rfl
  · rintro ⟨s, hs⟩
    let t := u + s
    have htge1 : 1 ≤ t := by dsimp only [t]; omega
    let h := t + 5
    have hh : 1 ≤ h := by dsimp only [h]; omega
    have hthreshold : t + 3*h + 7 ≤ 2^h := by
      have htpow : t ≤ 2 ^ t := le_two_pow t
      have hpow_eq : 2 ^ h = 32 * 2 ^ t := by
        dsimp only [h]
        rw [show t + 5 = 5 + t by omega, Nat.pow_add]
      rw [hpow_eq]
      dsimp only [h]
      omega
    have hb : u + s + 3*h + 7 ≤ 2^h := by
      dsimp only [t] at hthreshold
      exact hthreshold
    have hout := zero_or_exit_from (u := u) (x := x) (s := s) (h := h)
      hx hxu hh hb
    rcases hout with hzero | hexist
    · exact ⟨s + (2*h + 3), hzero⟩
    · rcases hexist with ⟨i, hi, hiExit⟩
      exfalso
      exact hs (s + i) (by omega) hiExit

end RumorH1.ExitRecurrence
