import H1FirstHit

/-!
# A177356 H1 — round 23: arbitrary formal words and first arrival at 0 or 1

This file proves the unrestricted formal-word implication (with possible
early arrival at 0 or 1), identifies first arrival with minimal raw words,
restricts unit arrivals to two residues modulo 16, and splits H1 into a
small-word existence statement and a unit-orbit statement.
-/
namespace RumorH1.SmallHit
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic
  RumorH1.SecondDiff RumorH1.FirstHit RumorH1.ExitSieve

def Raw (A y h r : Nat) : Prop :=
  1 ≤ h ∧ r ≤ 1 ∧ ∃ w : List Nat, Binary w ∧ w.length = h ∧
    2^h * y = A * Cw w + Dw w + r

def ClearBefore (A y h : Nat) : Prop :=
  ∀ i, 1 ≤ i → i < h → 1 < run A y i

def MinRaw (A y h r : Nat) : Prop :=
  Raw A y h r ∧ ∀ i, 1 ≤ i → i < h → ∀ s, ¬ Raw A y i s

def FirstSmall (A y h r : Nat) : Prop :=
  1 ≤ h ∧ r ≤ 1 ∧ run A y h = r ∧ ClearBefore A y h

theorem realize_before_small {A y r : Nat} {w : List Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) (hr : r ≤ 1) (hw : Binary w)
    (he : 2^w.length * y = A * Cw w + Dw w + r)
    (hc : ClearBefore A y w.length) :
    bits A y w.length = w ∧ run A y w.length = r := by
  induction w generalizing A y r with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, Cw, Dw,
      Nat.mul_zero, Nat.add_zero] at he ⊢
    have hy0 : y = r := by omega
    subst y
    simp [bits, run, hy0]
  | cons b u ih =>
    let Q := 2^u.length
    have hQpos : 0 < Q := Nat.pow_pos (by decide : 0 < 2)
    have hbu : Binary u := by
      intro z hz
      exact hw z (by simp [hz])
    have hb : b = 0 ∨ b = 1 := hw b (by simp)
    have hCwlt : Cw u < Q := by dsimp only [Q]; exact Cw_lt_pow u hbu
    have hDwBound := dw_bound hbu
    have hDwlt : Dw u < 2*Q := by dsimp only [Q] at hDwBound ⊢; omega
    let R := (A+1) * Cw u + Dw u + r
    have hRupper : R < Q * (A+3) := by
      have hC1 : (A+1) * (Cw u + 1) ≤ (A+1) * Q :=
        Nat.mul_le_mul_left (A+1) (by omega : Cw u + 1 ≤ Q)
      have hdist : (A+1) * (Cw u + 1) = (A+1)*Cw u + (A+1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hQA : Q * (A+3) = Q*(A+1) + 2*Q := by
        rw [show A+3 = (A+1)+2 by omega, Nat.mul_add, Nat.mul_comm Q 2]
      have hDr : Dw u + r ≤ 2*Q := by omega
      have hsum : R + (A+1) = ((A+1)*Cw u + (A+1)) + (Dw u + r) := by
        dsimp only [R]
        grind
      have hRadd : R + (A+1) ≤ Q*(A+3) := by
        rw [hsum, ← hdist]
        have h1 : (A+1)*(Cw u+1) + (Dw u+r) ≤ (A+1)*Q + 2*Q :=
          Nat.add_le_add hC1 hDr
        have h2 : (A+1)*Q + 2*Q = Q*(A+3) := by
          rw [hQA, Nat.mul_comm (A+1) Q]
        omega
      omega
    have hRnonneg : 0 ≤ R := Nat.zero_le _
    have hpow : 2^(u.length + 1) = 2*Q := by
      dsimp only [Q]
      rw [Nat.pow_succ, Nat.mul_comm]
    have he' : (2*Q) * y = A * (b*Q + Cw u) + (b*Q + Dw u + Cw u) + r := by
      have hlen : (b :: u).length = u.length + 1 := rfl
      have hh := he
      rw [hlen, hpow] at hh
      simpa [Cw, Dw, Q] using hh
    have hE : Q * (2*y) = Q * (b * (A+1)) + R := by
      dsimp only [R]
      have h1 : (2*Q)*y = Q*(2*y) := by grind
      have h2 : A*(b*Q+Cw u)+(b*Q+Dw u+Cw u)+r =
          Q*(b*(A+1)) + ((A+1)*Cw u+Dw u+r) := by grind
      rw [h2] at he'
      rw [← h1]
      exact he'
    let y' := (2*y) % (A+1)
    have hy'le : y' ≤ A+1 := by
      dsimp only [y']
      have := Nat.mod_lt (2*y) (by omega : 0 < A+1)
      omega
    -- Rule out the branch `R ≥ Q(A+1)`.
    have hRlt : R < Q * (A+1) := by
      apply Classical.byContradiction
      intro hnot
      have hRge : Q * (A+1) ≤ R := by omega
      cases u with
      | nil =>
        dsimp only [Q, R, Cw, Dw, List.length_nil, Nat.pow_zero,
          Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hRge hRupper hr
        omega
      | cons z zs =>
        have hnpos : 1 < (b :: z :: zs).length := by simp
        have hc1 : 1 < run A y 1 := hc 1 (by omega) hnpos
        rcases hb with hb0 | hb1
        · subst b
          have hEq0 : Q * (2*y) = R := by simpa using hE
          have hgeQ : Q*(A+1) ≤ Q*(2*y) := by omega
          have hge : A+1 ≤ 2*y := Nat.le_of_mul_le_mul_left hgeQ hQpos
          have hltQ : Q*(2*y) < Q*(A+3) := by omega
          have hlt : 2*y < A+3 := Nat.lt_of_mul_lt_mul_left hltQ
          have hy'1 : y' ≤ 1 := by
            dsimp only [y']
            have hcases : 2*y = A+1 ∨ 2*y = A+2 := by omega
            rcases hcases with h2 | h2
            · rw [h2, Nat.mod_self]
              omega
            · rw [h2]
              have hmod : (A+2) % (A+1) = 1 := by
                have : A+2 = 1 + (A+1) := by omega
                rw [this]
                have h2 : 1 + (A+1) = 1 + (A+1)*1 := by rw [Nat.mul_one]
                rw [h2, Nat.add_mul_mod_self_left]
                have : 1 % (A+1) = 1 := Nat.mod_eq_of_lt (by omega)
                exact this
              omega
          have hrun1 : run A y 1 = y' := rfl
          omega
        · subst b
          have hEq1 : Q * (2*y) = Q*(A+1) + R := by simpa using hE
          have hdist : Q * (2*(A+1)) = Q*(A+1) + Q*(A+1) := by
            rw [show 2*(A+1) = (A+1)+(A+1) by omega, Nat.mul_add]
          have hgeQ : Q * (2*(A+1)) ≤ Q*(2*y) := by omega
          have hge : 2*(A+1) ≤ 2*y := Nat.le_of_mul_le_mul_left hgeQ hQpos
          omega
    rcases hb with hb0 | hb1
    · subst b
      have hEq : Q * (2*y) = R := by simpa using hE
      have h2y_lt : 2*y < A+1 := by
        have hQ : Q * (2*y) < Q * (A+1) := by omega
        exact Nat.lt_of_mul_lt_mul_left hQ
      have hy' : y' = 2*y := by
        dsimp only [y']
        exact Nat.mod_eq_of_lt h2y_lt
      have hRneg : Q * y' = (A+1)*Cw u + Dw u + r := by
        rw [hy']; dsimp only [R] at hEq; exact hEq
      have hclear : ClearBefore (A+1) y' u.length := by
        intro i hi1 hilt
        have hci : 1 < run A y (i+1) := by
          apply hc (i+1) (by omega)
          simp
          omega
        have hrun : run (A+1) y' i = run A y (i+1) := by
          dsimp only [y']
          exact (restart A y i).symm
        rw [hrun]
        exact hci
      have hIH := ih (A := A+1) (y := y') (r := r) (by omega) (by omega)
        hr hbu (by simpa [List.length_cons] using hRneg) hclear
      have hbit0 : bit A y = 0 := by
        unfold bit
        simp [h2y_lt]
      have hy'def : (2*y) % (A+1) = y' := rfl
      constructor
      · change bit A y :: bits (A+1) ((2*y) % (A+1)) u.length = 0 :: u
        rw [hbit0, hy'def, hIH.1]
      · change run A y (u.length + 1) = r
        rw [restart A y u.length]
        rw [show (2*y) % (A+1) = y' from rfl]
        exact hIH.2
    · subst b
      have hEq : Q * (2*y) = Q * (A+1) + R := by simpa using hE
      have hge : A+1 ≤ 2*y := by
        have : Q*(A+1) ≤ Q*(2*y) := by omega
        exact Nat.le_of_mul_le_mul_left this hQpos
      have hlt : 2*y < 2*(A+1) := by
        have hQdist : Q*(2*(A+1)) = Q*(A+1) + Q*(A+1) := by
          rw [show 2*(A+1) = (A+1)+(A+1) by omega, Nat.mul_add]
        have hltmul : Q*(2*y) < Q*(2*(A+1)) := by omega
        exact Nat.lt_of_mul_lt_mul_left hltmul
      have hy' : y' = 2*y - (A+1) := by
        dsimp only [y']
        rw [Nat.mod_eq_sub_mod hge]
        exact Nat.mod_eq_of_lt (by omega)
      have hRneg : Q * y' = (A+1)*Cw u + Dw u + r := by
        rw [hy']
        have hdist : Q * (2*y - (A+1)) = Q*(2*y) - Q*(A+1) := by
          rw [Nat.mul_sub_left_distrib]
        rw [hdist]
        dsimp only [R] at hEq
        omega
      have hclear : ClearBefore (A+1) y' u.length := by
        intro i hi1 hilt
        have hci : 1 < run A y (i+1) := by
          apply hc (i+1) (by omega)
          simp
          omega
        have hrun : run (A+1) y' i = run A y (i+1) := by
          dsimp only [y']
          exact (restart A y i).symm
        rw [hrun]
        exact hci
      have hIH := ih (A := A+1) (y := y') (r := r) (by omega) (by omega)
        hr hbu (by simpa [List.length_cons] using hRneg) hclear
      have hbit1 : bit A y = 1 := by
        unfold bit
        have hnot : ¬ 2*y < A+1 := by omega
        simp [hnot]
      have hy'def : (2*y) % (A+1) = y' := rfl
      constructor
      · change bit A y :: bits (A+1) ((2*y) % (A+1)) u.length = 1 :: u
        rw [hbit1, hy'def, hIH.1]
      · change run A y (u.length + 1) = r
        rw [restart A y u.length]
        rw [show (2*y) % (A+1) = y' from rfl]
        exact hIH.2

theorem raw_forces_small {A y h r : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) (hw : Raw A y h r) :
    ∃ i, 1 ≤ i ∧ i ≤ h ∧ run A y i ≤ 1 := by
  rcases hw with ⟨hh, hr, w, hwb, hlen, he⟩
  by_cases hc : ClearBefore A y h
  · refine ⟨h, hh, Nat.le_refl h, ?_⟩
    have hrw := realize_before_small hA hy hr hwb (by simpa [hlen] using he)
      (by simpa [hlen] using hc)
    have hrun : run A y h = r := by
      exact (by simpa [hlen] using hrw.2)
    omega
  · dsimp only [ClearBefore] at hc
    have hex : ∃ i, 1 ≤ i ∧ i < h ∧ ¬ 1 < run A y i := by
      apply Classical.byContradiction
      intro hnone
      apply hc
      intro i hi1 hih
      apply Classical.byContradiction
      intro hnotgt
      exact hnone ⟨i, hi1, hih, hnotgt⟩
    rcases hex with ⟨i, hi1, hih, hnotgt⟩
    exact ⟨i, hi1, by omega, by omega⟩

theorem first_small_iff_min_raw {A y h r : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A) :
    FirstSmall A y h r ↔ MinRaw A y h r := by
  constructor
  · rintro ⟨hh, hr, hrun, hclear⟩
    have hbitslen : (bits A y h).length = h := RumorH1.Dyadic.bits_len hy h
    have hbinary : Binary (bits A y h) := by
      intro b hb
      exact RumorH1.Dyadic.bits_mem hy h b hb
    have haff := RumorH1.Bits.run_affine A y h hy
    have heq : 2^h * y = A * Cw (bits A y h) + Dw (bits A y h) + r := by
      have hcomm : Cw (bits A y h) * A = A * Cw (bits A y h) :=
        Nat.mul_comm (Cw (bits A y h)) A
      omega
    have hraw : Raw A y h r :=
      ⟨hh, hr, bits A y h, hbinary, hbitslen, heq⟩
    refine ⟨hraw, ?_⟩
    intro i hi1 hih s hrawi
    have hclear_i : ClearBefore A y i := by
      intro j hj1 hjlt
      exact hclear j hj1 (by omega)
    rcases hrawi with ⟨_, hs, wi, hwib, hleni, hei⟩
    have hreal := realize_before_small hA hy hs hwib
      (by simpa [hleni] using hei) (by simpa [hleni] using hclear_i)
    have hruni : run A y i = s := by simpa [hleni] using hreal.2
    have hgt := hclear i hi1 hih
    omega
  · rintro ⟨hraw, hmin⟩
    rcases hraw with ⟨hh, hr, w, hwb, hlen, he⟩
    have hclear : ClearBefore A y h := by
      intro i hi1 hih
      apply Classical.byContradiction
      intro hnotgt
      let s := run A y i
      have hs : s ≤ 1 := by omega
      have hwi : Binary (bits A y i) := by
        intro b hb
        exact RumorH1.Dyadic.bits_mem hy i b hb
      have hleni : (bits A y i).length = i := RumorH1.Dyadic.bits_len hy i
      have haff := RumorH1.Bits.run_affine A y i hy
      have hei : 2^i * y = A * Cw (bits A y i) + Dw (bits A y i) + s := by
        have hcomm : Cw (bits A y i) * A = A * Cw (bits A y i) :=
          Nat.mul_comm (Cw (bits A y i)) A
        dsimp only [s]
        omega
      have hrawi : Raw A y i s :=
        ⟨hi1, hs, bits A y i, hwi, hleni, hei⟩
      exact hmin i hi1 hih s hrawi
    have hreal := realize_before_small hA hy hr hwb
      (by simpa [hlen] using he) (by simpa [hlen] using hclear)
    refine ⟨hh, hr, ?_, hclear⟩
    simpa [hlen] using hreal.2

private theorem bit_zero_one_small (t x : Nat) :
    bit t x = 0 ∨ bit t x = 1 := by
  unfold bit
  by_cases h : 2*x < t+1
  · simp [h]
  · simp [h]

private theorem four_bits_residue {a b c r : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hr : r < 16)
    (hdiv : 16 ∣ (8*a + 4*b + 2*c + 1)*r + (5 + 8*a + 8*b + 6*c)) :
    (r+4) % 16 = 11 ∨ (r+4) % 16 = 15 := by
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl
  all_goals
    have hr16 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨
        r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨
        r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 := by omega
    rcases hr16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hdiv with ⟨q, hq⟩
      first | omega | decide

private theorem run_four_residue {B v : Nat} (hv : v ≤ B) (h4 : run B v 4 = 1) :
    (B+4) % 16 = 11 ∨ (B+4) % 16 = 15 := by
  let v1 := run B v 1
  let v2 := run B v 2
  let v3 := run B v 3
  let a := bit B v
  let b := bit (B+1) v1
  let c := bit (B+2) v2
  let d := bit (B+3) v3
  have ha : a = 0 ∨ a = 1 := bit_zero_one_small B v
  have hb : b = 0 ∨ b = 1 := bit_zero_one_small (B+1) v1
  have hc : c = 0 ∨ c = 1 := bit_zero_one_small (B+2) v2
  have hbits : bits B v 4 = [a,b,c,d] := by
    dsimp only [bits, v1, v2, v3, a, b, c, d]
    rfl
  have hCw : Cw (bits B v 4) = 8*a + 4*b + 2*c + d := by
    rw [hbits]
    simp [Cw]
    omega
  have hDw : Dw (bits B v 4) = 8*a + 8*b + 6*c + 4*d := by
    rw [hbits]
    simp [Dw, Cw]
    omega
  have haff := RumorH1.Bits.run_affine B v 4 hv
  have hEq : 16*v = 1 + (8*a + 4*b + 2*c + d)*B +
      (8*a + 8*b + 6*c + 4*d) := by
    have hh := haff
    rw [h4, hCw, hDw] at hh
    change 1 + (8*a+4*b+2*c+d)*B + (8*a+8*b+6*c+4*d) = 2^4*v at hh
    have h16 : 2^4 = 16 := by decide
    rw [h16] at hh
    omega
  have hd1 : d = 1 := by
    rcases bit_zero_one_small (B+3) v3 with hd0 | hd1
    · exfalso
      have hlt : 2*v3 < B+3+1 := by
        unfold bit at hd0
        by_cases hcc : 2*v3 < (B+3)+1
        · exact hcc
        · simp [hcc] at hd0
      have hrun4 : run B v 4 = (2*v3) % (B+3+1) := rfl
      rw [hrun4, Nat.mod_eq_of_lt hlt] at h4
      omega
    · exact hd1
  have hEq' : 16*v = (8*a + 4*b + 2*c + 1)*B +
      (5 + 8*a + 8*b + 6*c) := by
    rw [hd1] at hEq
    omega
  let q := B / 16
  let r := B % 16
  have hr : r < 16 := by
    dsimp only [r]
    exact Nat.mod_lt B (by decide : 0 < 16)
  have hdm := Nat.div_add_mod B 16
  have hB : B = 16*q + r := by
    dsimp only [q, r]
    rw [Nat.mul_comm 16 (B/16)] at hdm
    omega
  let K := 8*a + 4*b + 2*c + 1
  let C0 := 5 + 8*a + 8*b + 6*c
  have hEqB : 16*v = K*(16*q+r) + C0 := by
    have hh := hEq'
    rw [hB] at hh
    exact hh
  have hdistK : K*(16*q+r) + C0 = 16*(K*q) + (K*r + C0) := by
    rw [Nat.mul_add]
    rw [show K*(16*q) = 16*(K*q) by
      rw [← Nat.mul_assoc K 16 q, Nat.mul_comm K 16, Nat.mul_assoc 16 K q]]
    omega
  have hExact : 16*v = 16*(K*q) + (K*r + C0) := by
    rw [hEqB, hdistK]
  have hrem : K*r + C0 = 16*(v - K*q) := by omega
  have hdiv : 16 ∣ K*r + C0 := ⟨v - K*q, hrem⟩
  have hres := four_bits_residue ha hb hc hr hdiv
  have hB4 : B+4 = (r+4) + 16*q := by omega
  have hmod : (B+4) % 16 = (r+4) % 16 := by
    rw [hB4]
    rw [Nat.mul_comm 16 q]
    exact Nat.add_mul_mod_self_right (r+4) q 16
  rw [hmod]
  exact hres

theorem unit_layer_mod16 {A y h : Nat}
    (hy : y ≤ A) (hh : 4 ≤ h) (he : run A y h = 1) :
    (A+h) % 16 = 11 ∨ (A+h) % 16 = 15 := by
  let k := h - 4
  let B := A + k
  let v := run A y k
  have hk : k + 4 = h := by dsimp only [k]; omega
  have hv : v ≤ B := by
    dsimp only [v, B]
    exact run_le_layer hy k
  have h4 : run B v 4 = 1 := by
    dsimp only [B, v]
    rw [← run_add A y k 4, hk]
    exact he
  have hres := run_four_residue hv h4
  have hB4 : B + 4 = A + h := by dsimp only [B, k]; omega
  rwa [hB4] at hres

def HasSmallWord : Prop :=
  ∀ A y : Nat, 16 ≤ A → 2 ≤ y → y ≤ A → ∃ h r, Raw A y h r

def UnitDies : Prop :=
  ∀ T : Nat, 16 ≤ T → (T % 16 = 11 ∨ T % 16 = 15) → Dies T 1

private theorem dies_from_unit_layer {t x T : Nat}
    (hxt : x ≤ t) (hT : T = t + (T - t)) (hd : 4 ≤ T - t) (hT16 : 16 ≤ T)
    (hval : run t x (T-t) = 1)
    (hU : UnitDies) : Dies t x := by
  have hmod := unit_layer_mod16 hxt hd hval
  rw [← hT] at hmod
  have hdies := hU T hT16 hmod
  rcases hdies with ⟨k, hk⟩
  refine ⟨(T-t)+k, ?_⟩
  have hA : t + (T-t) = T := by omega
  rw [run_add t x (T-t) k, hA, hval]
  exact hk

theorem h1_iff_word_and_unit :
    AllDie ↔ HasSmallWord ∧ UnitDies := by
  constructor
  · intro hAll
    constructor
    · intro A y hA hy2 hyA
      have hdies := hAll A y (by omega) hyA
      rcases hdies with ⟨k, hkzero⟩
      have hkpos : 1 ≤ k := by
        apply Classical.byContradiction
        intro hknot
        have hk0 : k = 0 := by omega
        subst k
        simp [run] at hkzero
        omega
      have hbitslen : (bits A y k).length = k := RumorH1.Dyadic.bits_len hyA k
      have hbinary : Binary (bits A y k) := by
        intro b hb
        exact RumorH1.Dyadic.bits_mem hyA k b hb
      have haff := RumorH1.Bits.run_affine A y k hyA
      have he : 2^k * y = A*Cw (bits A y k) + Dw (bits A y k) + 0 := by
        have hcomm : Cw (bits A y k) * A = A*Cw (bits A y k) :=
          Nat.mul_comm (Cw (bits A y k)) A
        omega
      exact ⟨k, 0, hkpos, by decide, bits A y k, hbinary, hbitslen, he⟩
    · intro T hT16 hmod
      exact hAll T 1 (by decide) (by omega)
  · rintro ⟨hW, hU⟩ t x hx1 hxt
    let A := t + 16
    let y := run t x 16
    have hAge : 16 ≤ A := by dsimp only [A]; omega
    have hA1 : 1 ≤ A := by omega
    have hyA : y ≤ A := by
      dsimp only [y, A]
      exact run_le_layer (t := t) (x := x) hxt 16
    by_cases hy0 : y = 0
    · refine ⟨16, ?_⟩
      exact hy0
    · by_cases hy1 : y = 1
      · have hval : run t x (A - t) = 1 := by
          have hsub : A - t = 16 := by dsimp only [A]; omega
          rw [hsub]
          exact hy1
        have hTsub : A = t + (A - t) := by omega
        exact dies_from_unit_layer hxt hTsub (by dsimp only [A]; omega) hAge hval hU
      · have hy2 : 2 ≤ y := by omega
        rcases hW A y hAge hy2 hyA with ⟨h, r, hraw⟩
        rcases raw_forces_small hA1 hyA hraw with ⟨i, hi1, hile, hiSmall⟩
        have hrun_i : run t x (16+i) = run A y i := by
          dsimp only [A, y]
          exact run_add t x 16 i
        by_cases hi0 : run A y i = 0
        · refine ⟨16+i, ?_⟩
          rw [hrun_i]
          exact hi0
        · have hival : run A y i = 1 := by omega
          have hval : run t x (((t+16+i) - t)) = 1 := by
            have hsub : t+16+i - t = 16+i := by omega
            rw [hsub, hrun_i, hival]
          have hTsub : t+16+i = t + ((t+16+i)-t) := by omega
          have hT16 : 16 ≤ t+16+i := by omega
          exact dies_from_unit_layer hxt hTsub (by omega) hT16 hval hU

private theorem exists_minimal_le_small {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, t < k → P t → False := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases hlt : ∃ k, k < M ∧ P k
    · rcases hlt with ⟨k, hkM, hPk⟩
      rcases ih k hkM ⟨k, Nat.le_refl k, hPk⟩ with
        ⟨m, hmk, hPm, hmin⟩
      exact ⟨m, by omega, hPm, fun t ht hPt => hmin t ht hPt⟩
    · rcases h with ⟨k, hkM, hPk⟩
      have hkEq : k = M := by
        have hnot : ¬ k < M := fun hklt => hlt ⟨k, hklt, hPk⟩
        omega
      subst k
      exact ⟨M, Nat.le_refl M, hPk,
        fun t ht hPt => hlt ⟨t, ht, hPt⟩⟩

theorem unit_next_small_exists (hW : HasSmallWord) {T : Nat} (hT : 16 ≤ T) :
    ∃ h r, FirstSmall T 1 h r := by
  have hrun1 : run T 1 1 = 2 := by
    change (2*1) % (T+1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  let A := T+1
  have hAge : 16 ≤ A := by dsimp only [A]; omega
  have hA1 : 1 ≤ A := by omega
  rcases hW A 2 hAge (by decide) (by dsimp only [A]; omega) with ⟨h, r, hraw⟩
  rcases raw_forces_small hA1 (by dsimp only [A]; omega) hraw with
    ⟨i, hi1, hile, hiSmall⟩
  have hEx : ∃ d, d ≤ 1+i ∧ (1 ≤ d ∧ run T 1 d ≤ 1) := by
    refine ⟨1+i, Nat.le_refl _, by omega, ?_⟩
    have hrun_eq : run T 1 (1+i) = run (T+1) (run T 1 1) i :=
      run_add T 1 1 i
    rw [hrun_eq, hrun1]
    exact hiSmall
  rcases exists_minimal_le_small
      (P := fun d => 1 ≤ d ∧ run T 1 d ≤ 1) hEx with
    ⟨d, hdm, hdP, hdmin⟩
  have hd1 : 1 ≤ d := hdP.1
  have hdsmall : run T 1 d ≤ 1 := hdP.2
  have hclear : ClearBefore T 1 d := by
    intro j hj1 hjlt
    apply Classical.byContradiction
    intro hnotgt
    have hjsmall : run T 1 j ≤ 1 := by omega
    exact hdmin j hjlt ⟨hj1, hjsmall⟩
  exact ⟨d, run T 1 d, ⟨hd1, hdsmall, rfl, hclear⟩⟩

theorem first_small_unique {A y h r h' r' : Nat}
    (hA : 1 ≤ A) (hy : y ≤ A)
    (h1 : FirstSmall A y h r) (h2 : FirstSmall A y h' r') :
    h = h' ∧ r = r' := by
  have hm1 : MinRaw A y h r := (first_small_iff_min_raw hA hy).mp h1
  have hm2 : MinRaw A y h' r' := (first_small_iff_min_raw hA hy).mp h2
  have hraw1 : Raw A y h r := hm1.1
  have hraw2 : Raw A y h' r' := hm2.1
  by_cases hlt : h < h'
  · exfalso
    exact hm2.2 h (hraw1.1) hlt r hraw1
  · by_cases hgt : h' < h
    · exfalso
      exact hm1.2 h' hraw2.1 hgt r' hraw2
    · have heq : h = h' := by omega
      subst h'
      have hr1 : run A y h = r := h1.2.2.1
      have hr2 : run A y h = r' := h2.2.2.1
      exact ⟨rfl, by omega⟩

end RumorH1.SmallHit
