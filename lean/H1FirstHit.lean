import H1ResiduePack

/-!
# A177356 H1 — round 22: exact arithmetic criterion for the first zero

This file proves the sufficiency of a supplied binary quotient word when
`2^h ≤ A`, extracts the unique odd code from the current state, and
connects the local first-zero test to kept exit vertices.
-/
namespace RumorH1.FirstHit
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic
  RumorH1.SecondDiff RumorH1.ExitSieve

def Binary (w : List Nat) : Prop := ∀ b ∈ w, b = 0 ∨ b = 1

theorem dw_bound {w : List Nat} (hw : Binary w) :
    Dw w + w.length + 2 ≤ 2 * 2^w.length := by
  induction w with
  | nil => simp [Dw]
  | cons b u ih =>
    have hb : b = 0 ∨ b = 1 := hw b (by simp)
    have htail : Binary u := by
      intro z hz
      exact hw z (by simp [hz])
    have hbtail := ih htail
    have hcu : Cw u < 2^u.length := Cw_lt_pow u htail
    have hdw : Dw (b :: u) = b * 2^u.length + Dw u + Cw u := rfl
    have hlen : (b :: u).length = u.length + 1 := rfl
    rw [hdw, hlen]
    have hpow : 2^(u.length + 1) = 2 * 2^u.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    rcases hb with hb0 | hb1
    · subst b
      omega
    · subst b
      omega

private theorem binary_tail {b : Nat} {u : List Nat} (hw : Binary (b :: u)) :
    Binary u := by
  intro z hz
  exact hw z (by simp [hz])

theorem realize_zero_word {w : List Nat} {A y : Nat}
    (hw : Binary w) (hy : y ≤ A) (hP : 2^w.length ≤ A)
    (he : 2^w.length * y = A * Cw w + Dw w) :
    bits A y w.length = w ∧ run A y w.length = 0 := by
  induction w generalizing A y with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero, Nat.one_mul, Cw, Dw,
      Nat.mul_zero, Nat.add_zero] at he ⊢
    have hy0 : y = 0 := by omega
    subst y
    simp [bits, run]
  | cons b u ih =>
    let Q := 2^u.length
    have hQpos : 0 < Q := Nat.pow_pos (by decide : 0 < 2)
    have hP2 : 2 * Q ≤ A := by
      have hh := hP
      simp only [List.length_cons, Nat.pow_succ] at hh
      have hmul : 2^u.length * 2 = 2 * Q := by dsimp only [Q]; rw [Nat.mul_comm]
      omega
    have hApos : 0 < A := by omega
    have hbu : Binary u := binary_tail hw
    have hb : b = 0 ∨ b = 1 := hw b (by simp)
    have hCwlt : Cw u < Q := by dsimp only [Q]; exact Cw_lt_pow u hbu
    have hDwBound := dw_bound hbu
    have hDwlt : Dw u < 2 * Q := by dsimp only [Q] at hDwBound ⊢; omega
    have hRlt : (A + 1) * Cw u + Dw u < Q * (A + 1) := by
      have hQ1 : Q ≤ A + 1 := by omega
      have hC1 : (A+1) * (Cw u + 1) ≤ (A+1) * Q :=
        Nat.mul_le_mul_left (A+1) (by omega : Cw u + 1 ≤ Q)
      have hDle : Dw u < A + 1 := by omega
      have hdist : (A+1) * (Cw u + 1) = (A+1)*Cw u + (A+1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hcomm : Q*(A+1) = (A+1)*Q := Nat.mul_comm Q (A+1)
      omega
    let R := (A + 1) * Cw u + Dw u
    have he' : 2^(u.length + 1) * y =
        A * (b * Q + Cw u) + (b * Q + Dw u + Cw u) := by
      simpa [Cw, Dw, List.length_cons, Q] using he
    have hpow : 2^(u.length + 1) = 2 * Q := by
      dsimp only [Q]
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow] at he'
    have hE : Q * (2*y) = Q * (b * (A+1)) + R := by
      dsimp only [R]
      have h1 : (2*Q)*y = Q*(2*y) := by grind
      have h2 : A*(b*Q+Cw u)+(b*Q+Dw u+Cw u) =
          Q*(b*(A+1)) + ((A+1)*Cw u+Dw u) := by
        grind
      rw [h2] at he'
      rw [← h1]
      exact he'
    let y' := (2*y) % (A+1)
    have hy'le : y' ≤ A+1 := by
      dsimp only [y']
      have := Nat.mod_lt (2*y) (by omega : 0 < A+1)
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
      have hRneg : Q * y' = (A+1)*Cw u + Dw u := by
        rw [hy']; dsimp only [R] at hEq; exact hEq
      have hP_tail : Q ≤ A+1 := by omega
      have hIH := ih hbu (by omega : y' ≤ A+1) hP_tail hRneg
      have hbit0' : bit A y = 0 := by
        unfold bit
        simp [h2y_lt]
      constructor
      · change bit A y :: bits (A+1) ((2*y) % (A+1)) u.length = 0 :: u
        have hy'def : (2*y) % (A+1) = y' := rfl
        rw [hbit0', hy'def, hIH.1]
      · change run A y (u.length + 1) = 0
        rw [restart A y u.length]
        have hy'def : (2*y) % (A+1) = y' := rfl
        rw [hy'def]
        exact hIH.2
    · subst b
      have hEq : Q * (2*y) = Q * (A+1) + R := by
        simpa using hE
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
      have hRneg : Q * y' = R := by
        rw [hy']
        have hdist : Q * (2*y - (A+1)) = Q*(2*y) - Q*(A+1) := by
          rw [Nat.mul_sub_left_distrib]
        rw [hdist]
        omega
      have hP_tail : Q ≤ A+1 := by omega
      have hIH := ih hbu (by omega : y' ≤ A+1) hP_tail hRneg
      have hbit1 : bit A y = 1 := by
        unfold bit
        have hnot : ¬ 2*y < A+1 := by omega
        simp [hnot]
      constructor
      · change bit A y :: bits (A+1) ((2*y) % (A+1)) u.length = 1 :: u
        have hy'def : (2*y) % (A+1) = y' := rfl
        rw [hbit1, hy'def, hIH.1]
      · change run A y (u.length + 1) = 0
        rw [restart A y u.length]
        have hy'def : (2*y) % (A+1) = y' := rfl
        rw [hy'def]
        exact hIH.2

def FirstZero (A y h : Nat) : Prop :=
  1 ≤ h ∧ 0 < run A y (h-1) ∧ run A y h = 0

def approxQ (A y h : Nat) : Nat := (2^h * y) / A

def oddCode (m : Nat) : Nat := if m % 2 = 1 then m else m-1

def Hit (A y h : Nat) : Prop :=
  let m := approxQ A y h
  let c := oddCode m
  0 < m ∧ 2^h * y = A*c + Dw (natToBits h c)

private theorem bit_binary (t x : Nat) : bit t x = 0 ∨ bit t x = 1 := by
  unfold bit
  by_cases h : 2*x < t+1
  · simp [h]
  · simp [h]

private theorem pow_two_even {h : Nat} (hh : 1 ≤ h) :
    (2^h) % 2 = 0 := by
  have hp : 2^h = 2 * 2^(h-1) := by
    have hEq : h = (h-1)+1 := by omega
    calc 2^h = 2^((h-1)+1) := congrArg (fun k => 2^k) hEq
      _ = 2^(h-1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2^(h-1) := Nat.mul_comm _ _
  rw [hp]
  exact Nat.mul_mod_right 2 (2^(h-1))

private theorem bits_last_decomp (A y h : Nat) (hh : 1 ≤ h) :
    ∃ pre lb, bits A y h = pre ++ [lb] ∧
      lb = bit (A + (h-1)) (run A y (h-1)) := by
  let v := run A y (h-1)
  let pre := bits A y (h-1)
  let lb := bit (A + (h-1)) v
  refine ⟨pre, lb, ?_, rfl⟩
  have hsplit : bits A y h =
      bits A y (h-1) ++ bits (A + (h-1)) v 1 := by
    have hEq : h = (h-1) + 1 := by omega
    rw [hEq]
    exact bits_append A y (h-1) 1
  rw [hsplit]
  congr 1

private theorem oddCode_odd {m : Nat} (hm : 0 < m) : (oddCode m) % 2 = 1 := by
  unfold oddCode
  by_cases h : m % 2 = 1
  · simp [h]
  · have hz : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exact h0
      · exact False.elim (h h1)
    simp [h]
    have hdiv := Nat.div_add_mod m 2
    have hmul : m = 2*(m/2) := by omega
    have hq : 1 ≤ m/2 := by omega
    have hsub : m - 1 = 1 + 2*(m/2 - 1) := by omega
    rw [hsub, Nat.add_mul_mod_self_left]

private theorem oddCode_pos {m : Nat} (hm : 0 < m) : 0 < oddCode m := by
  unfold oddCode
  by_cases h : m % 2 = 1
  · simp [h]; omega
  · simp [h]
    have hz : m % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
      · exact h0
      · exact False.elim (h h1)
    have hmul : m = 2*(m/2) := by
      have := Nat.div_add_mod m 2
      omega
    omega

private theorem first_zero_of_hit {A y h : Nat}
    (hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A)
    (hHit : Hit A y h) : FirstZero A y h := by
  dsimp only [Hit] at hHit
  rcases hHit with ⟨hmpos, he⟩
  let P := 2^h
  let m := approxQ A y h
  let c := oddCode m
  have hApos : 0 < A := by omega
  have hPpos : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have hmeq : m = (P*y)/A := rfl
  have hmle : m ≤ P := by
    have h1 : m * A ≤ P*y := by
      have := Nat.div_mul_le_self (P*y) A
      have hm1 : (P*y)/A * A = m*A := by rfl
      omega
    have h2 : P*y ≤ P*A := Nat.mul_le_mul_left P hyA
    have h3 : m*A ≤ P*A := by omega
    exact Nat.le_of_mul_le_mul_right h3 hApos
  have hmodd : c % 2 = 1 := oddCode_odd (by dsimp only [c, m] at hmpos ⊢; exact hmpos)
  have hcpos : 0 < c := oddCode_pos (by exact hmpos)
  have hPeven : P % 2 = 0 := by dsimp only [P]; exact pow_two_even hh
  have hclt : c < P := by
    dsimp only [c]
    by_cases hm : m % 2 = 1
    · have hcm : oddCode m = m := by unfold oddCode; simp [hm]
      rw [hcm]
      apply Classical.byContradiction
      intro hnot
      have hmP : m = P := by omega
      rw [hmP] at hm
      omega
    · have hcm : oddCode m = m - 1 := by unfold oddCode; simp [hm]
      rw [hcm]
      omega
  have hbinary : Binary (natToBits h c) := by
    intro b hb
    exact natToBits_mem h c b hb
  have hCw : Cw (natToBits h c) = c := Cw_natToBits h c hclt
  have hPw : 2^(natToBits h c).length ≤ A := by
    simpa [natToBits_length] using hP
  have heW : 2^(natToBits h c).length * y =
      A * Cw (natToBits h c) + Dw (natToBits h c) := by
    simpa [P, natToBits_length, hCw] using he
  have hreal := realize_zero_word (w := natToBits h c) hbinary hyA hPw heW
  have hbitsEq : bits A y h = natToBits h c := by
    rcases hreal with ⟨hb, _⟩
    rwa [natToBits_length] at hb
  refine ⟨hh, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    intro hvzero
    let v := run A y (h-1)
    rcases bits_last_decomp A y h hh with ⟨pre, lb, hsplit, hlb⟩
    have hbitsCw : Cw (bits A y h) = c := by
      rw [hbitsEq]
      exact hCw
    have hCwSplit : Cw (bits A y h) = 2 * Cw pre + lb := by
      rw [hsplit, Cw_append]
      simp [Cw]
      omega
    have hlbval : lb = 1 := by
      have hbitbin := bit_binary (A + (h-1)) v
      have hcEq : c = 2 * Cw pre + lb := by omega
      rcases hbitbin with hbit0 | hbit1
      · have hlb0 : lb = 0 := by
          rw [hlb]
          simpa [v] using hbit0
        rw [hlb0] at hcEq
        have : c % 2 = 0 := by
          rw [hcEq]
          exact Nat.mul_mod_right 2 (Cw pre)
        omega
      · have hlb1 : lb = 1 := by
          rw [hlb]
          simpa [v] using hbit1
        exact hlb1
    have hlbzero : lb = 0 := by
      rw [hlb]
      rw [hvzero]
      unfold bit
      simp
    omega
  · rcases hreal with ⟨_, hr⟩
    rwa [natToBits_length] at hr

private theorem even_succ_of_odd {c : Nat} (h : c % 2 = 1) :
    (c+1) % 2 = 0 := by
  have hdm := Nat.div_add_mod c 2
  have hc : c = 2*(c/2)+1 := by omega
  have hcp : c+1 = 2*(c/2+1) := by omega
  rw [hcp]
  exact Nat.mul_mod_right 2 (c/2+1)

private theorem hit_of_first_zero {A y h : Nat}
    (_hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A)
    (hF : FirstZero A y h) : Hit A y h := by
  rcases hF with ⟨_, hprevpos, hrun0⟩
  let P := 2^h
  let w := bits A y h
  let C := Cw w
  let D := Dw w
  have hPpos : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have hApos : 0 < A := by omega
  have hwlen : w.length = h := bits_length A y h
  have hbinary : Binary w := by
    intro b hb
    exact bits_mem hyA h b hb
  have hCwlt : C < P := by
    dsimp only [C, P]
    rw [← hwlen]
    exact Cw_lt_pow w hbinary
  have hDwBound := dw_bound hbinary
  have hDlt : D < 2*P := by
    have hb := hDwBound
    dsimp only [w] at hb
    rw [hwlen] at hb
    dsimp only [D, P, w]
    omega
  have haff := RumorH1.Bits.run_affine A y h hyA
  have hPy : P*y = A*C + D := by
    have haff' := haff
    rw [Nat.mul_comm (Cw (bits A y h)) A] at haff'
    dsimp only [P, C, D, w] at hrun0 haff' ⊢
    omega
  -- last bit is 1
  let v := run A y (h-1)
  rcases bits_last_decomp A y h hh with ⟨pre, lb, hsplit, hlb⟩
  have hrunStep : run A y h = (2*v) % (A+h) := by
    dsimp only [v]
    have hEq : h = (h-1)+1 := by omega
    rw [hEq]
    change (2 * run A y (h-1)) % (A + (h-1) + 1) = _
    congr 1
  have hlb1 : lb = 1 := by
    rcases bit_binary (A + (h-1)) v with hb0 | hb1
    · exfalso
      have hlt : 2*v < A+h := by
        unfold bit at hb0
        by_cases hc : 2*v < A + (h-1) + 1
        · have : A + (h-1) + 1 = A+h := by omega
          omega
        · simp [hc] at hb0
      have hvpos : 0 < v := by dsimp only [v]; exact hprevpos
      have hltmod : (2*v) % (A+h) = 2*v := Nat.mod_eq_of_lt hlt
      omega
    · rw [hlb]
      simpa [v] using hb1
  have hCcalc : C = 2 * Cw pre + 1 := by
    dsimp only [C, w]
    rw [hsplit, Cw_append]
    simp [Cw, hlb1]
    omega
  have hCodd : C % 2 = 1 := by
    rw [hCcalc]
    rw [show 2*Cw pre + 1 = 1 + 2*(Cw pre) by omega]
    rw [Nat.add_mul_mod_self_left]
  have hCpos : 0 < C := by omega
  let m := approxQ A y h
  let c := oddCode m
  have hDlt2A : D < 2*A := by omega
  have hDdivlt : D / A < 2 := by
    apply Nat.div_lt_of_lt_mul
    omega
  have hmEq : m = C + D/A := by
    dsimp only [m, approxQ]
    rw [hPy]
    exact Nat.mul_add_div hApos C D
  have hmcases : m = C ∨ m = C + 1 := by
    by_cases hq0 : D/A = 0
    · left
      calc m = C + D/A := hmEq
        _ = C + 0 := by rw [hq0]
        _ = C := Nat.add_zero C
    · right
      have hq1 : D/A = 1 := by
        have hle : D/A ≤ 1 := Nat.le_of_lt_succ hDdivlt
        have hpos : 1 ≤ D/A := by
          exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
        exact Nat.le_antisymm hle hpos
      calc m = C + D/A := hmEq
        _ = C + 1 := by rw [hq1]
  have hcEq : c = C := by
    dsimp only [c]
    rcases hmcases with hmC | hmC1
    · have hoddC : oddCode C = C := by
        unfold oddCode
        simp [hCodd]
      rw [hmC]
      exact hoddC
    · have heven : (C+1) % 2 = 0 := even_succ_of_odd hCodd
      have hodd : oddCode (C+1) = C := by
        unfold oddCode
        simp [heven]
      rw [hmC1]
      exact hodd
  have hbitsNat : natToBits h C = w := by
    symm
    apply Cw_inj
    · rw [hwlen, natToBits_length]
    · exact hbinary
    · exact natToBits_mem h C
    · rw [Cw_natToBits h C hCwlt]
  dsimp only [Hit]
  refine ⟨?_, ?_⟩
  · change 0 < m
    rcases hmcases with hm | hm <;> rw [hm] <;> omega
  · change 2^h*y = A*c + Dw (natToBits h c)
    rw [hcEq, hbitsNat]
    simpa [C, D, P, w] using hPy

theorem first_zero_iff_hit {A y h : Nat}
    (hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A) :
    FirstZero A y h ↔ Hit A y h := by
  constructor
  · exact hit_of_first_zero hy hyA hh hP
  · exact first_zero_of_hit hy hyA hh hP

private theorem exists_minimal_le {P : Nat → Prop} {M : Nat}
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

private theorem exists_local_window {t d : Nat} (ht : 10 ≤ t) (htd : t < d) :
    ∃ j h, j + h = d ∧ 1 ≤ j ∧ 1 ≤ h ∧
      2^h ≤ t+j ∧ t+j ≤ 2^(h+1) := by
  let P : Nat → Prop := fun j => 2^(d-j) ≤ t+j
  have hex : ∃ j, j ≤ d-1 ∧ P j := by
    refine ⟨d-1, Nat.le_refl _, ?_⟩
    dsimp only [P]
    have hsub : d - (d-1) = 1 := by omega
    rw [hsub]
    omega
  rcases exists_minimal_le (P := P) (M := d-1) hex with ⟨j, hjm, hPj, hmin⟩
  have hjne0 : j ≠ 0 := by
    intro hj0
    have hP0 : P 0 := by rwa [hj0] at hPj
    dsimp only [P] at hP0
    have hP0' : 2^d ≤ t := by simpa using hP0
    have hdlt : d < 2^d := Nat.lt_two_pow_self
    omega
  have hj1 : 1 ≤ j := by omega
  let h := d - j
  have hjm' : j ≤ d - 1 := hjm
  have hh1 : 1 ≤ h := by dsimp only [h]; omega
  have hsum : j + h = d := by dsimp only [h]; omega
  have hlow : 2^h ≤ t+j := by
    dsimp only [h]
    exact hPj
  have hnot : ¬ P (j-1) := hmin (j-1) (by omega)
  have hexp : d - (j-1) = h + 1 := by dsimp only [h]; omega
  have hprev : ¬ (2^(h+1) ≤ t+(j-1)) := by
    intro hle
    apply hnot
    dsimp only [P]
    rwa [hexp]
  have hup : t+j ≤ 2^(h+1) := by omega
  exact ⟨j, h, hsum, hj1, hh1, hlow, hup⟩

def MeetsTarget (t x : Nat) : Prop :=
  ∃ j h : Nat, 1 ≤ h ∧ 2^h ≤ t+j ∧ t+j ≤ 2^(h+1) ∧
    0 < run t x j ∧ Hit (t+j) (run t x j) h

theorem kept_dies_iff_meets {t x : Nat} (hk : Kept t x) :
    Dies t x ↔ MeetsTarget t x := by
  rcases hk with ⟨hV, hpos, hnone⟩
  rcases hV with ⟨ht10, hx1, hxt, hE⟩
  have hrun_t_pos : 0 < run t x t := by
    have hp := hpos
    unfold posAt at hp
    have hidx : 2*t - t = t := by omega
    rwa [hidx] at hp
  constructor
  · rintro ⟨k, hkzero⟩
    have hkpos : 1 ≤ k := by
      apply Classical.byContradiction
      intro hknot
      have hk0 : k = 0 := by omega
      subst k
      simp [run] at hkzero
      omega
    rcases exists_minimal_le (P := fun d => run t x d = 0)
        ⟨k, Nat.le_refl k, hkzero⟩ with ⟨d, hdk, hdz, hdmin⟩
    have hdpos : 1 ≤ d := by
      apply Classical.byContradiction
      intro hdnot
      have hd0 : d = 0 := by omega
      subst d
      simp [run] at hdz
      omega
    have htd : t < d := by
      apply Classical.byContradiction
      intro htdnot
      have hzerot : run t x t = 0 := zero_at_of_dies_of_le hdz (by omega)
      omega
    rcases exists_local_window ht10 htd with ⟨j, h, hjh, hj1, hh1, hP, hUp⟩
    let y := run t x j
    have hypos : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hy0
      exact hdmin j (by omega) hy0
    have hyA : y ≤ t+j := by
      dsimp only [y]
      exact run_le_layer (t := t) (x := x) hxt j
    have hy1 : 1 ≤ y := by omega
    have hF : FirstZero (t+j) y h := by
      refine ⟨hh1, ?_, ?_⟩
      · have hprev : run (t+j) y (h-1) = run t x (d-1) := by
          dsimp only [y]
          have hidx : j + (h-1) = d-1 := by omega
          rw [← hidx]
          exact (run_add t x j (h-1)).symm
        rw [hprev]
        apply Nat.pos_of_ne_zero
        intro hz
        exact hdmin (d-1) (by omega) hz
      · dsimp only [y]
        rw [← run_add t x j h, hjh]
        exact hdz
    have hHit : Hit (t+j) y h :=
      (first_zero_iff_hit hy1 hyA hh1 hP).mp hF
    exact ⟨j, h, hh1, hP, hUp, hypos, hHit⟩
  · rintro ⟨j, h, hh1, hP, hUp, hypos, hHit⟩
    let y := run t x j
    have hy1 : 1 ≤ y := by omega
    have hyA : y ≤ t+j := by
      dsimp only [y]
      exact run_le_layer (t := t) (x := x) hxt j
    have hF : FirstZero (t+j) y h :=
      (first_zero_iff_hit hy1 hyA hh1 hP).mpr hHit
    refine ⟨j + h, ?_⟩
    dsimp only [y] at hF
    rw [run_add t x j h]
    exact hF.2.2

theorem h1_iff_meets :
    AllDie ↔ ∀ t x, Kept t x → MeetsTarget t x := by
  constructor
  · intro hAll t x hk
    have hdies : Dies t x := by
      apply hAll t x
      · exact hk.1.2.1
      · exact hk.1.2.2.1
    exact (kept_dies_iff_meets hk).mp hdies
  · intro hMeets
    apply h1_iff_kept.mpr
    intro t x hk
    exact (kept_dies_iff_meets hk).mpr (hMeets t x hk)

theorem hit_shift {A y h : Nat}
    (hy : 1 ≤ y) (hyA : y ≤ A) (hh : 1 ≤ h) (hP : 2^h ≤ A)
    (hHit : Hit A y h) :
    let P := 2^h
    let c := oddCode (approxQ A y h)
    Hit (A+P) (y+c) h ∧ oddCode (approxQ (A+P) (y+c) h) = c := by
  let P := 2^h
  let m := approxQ A y h
  let c := oddCode m
  have hApos : 0 < A := by omega
  have hPpos : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have hAPpos : 0 < A+P := by omega
  have hmpos : 0 < m := hHit.1
  have he : P*y = A*c + Dw (natToBits h c) := hHit.2
  have hcpos : 0 < c := oddCode_pos hmpos
  have hcodd : c % 2 = 1 := oddCode_odd hmpos
  have hbinary : Binary (natToBits h c) := by
    intro b hb
    exact natToBits_mem h c b hb
  have hDwBound := dw_bound hbinary
  have hDlt : Dw (natToBits h c) < 2*P := by
    rw [natToBits_length] at hDwBound
    dsimp only [P]
    omega
  let D := Dw (natToBits h c)
  have hNumer : P*(y+c) = (A+P)*c + D := by
    have hdist : P*(y+c) = P*y + P*c := by rw [Nat.mul_add]
    rw [hdist, he]
    dsimp only [D]
    grind
  have hDdivlt : D/(A+P) < 2 := by
    apply Nat.div_lt_of_lt_mul
    omega
  have hm'Eq : approxQ (A+P) (y+c) h = c + D/(A+P) := by
    dsimp only [approxQ]
    rw [hNumer]
    exact Nat.mul_add_div hAPpos c D
  have hm'cases : approxQ (A+P) (y+c) h = c ∨
      approxQ (A+P) (y+c) h = c+1 := by
    by_cases hq0 : D/(A+P) = 0
    · left
      calc approxQ (A+P) (y+c) h = c + D/(A+P) := hm'Eq
        _ = c+0 := by rw [hq0]
        _ = c := Nat.add_zero c
    · right
      have hq1 : D/(A+P) = 1 := by
        have hle : D/(A+P) ≤ 1 := Nat.le_of_lt_succ hDdivlt
        have hpos : 1 ≤ D/(A+P) := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq0)
        exact Nat.le_antisymm hle hpos
      calc approxQ (A+P) (y+c) h = c + D/(A+P) := hm'Eq
        _ = c+1 := by rw [hq1]
  have hOddCode : oddCode (approxQ (A+P) (y+c) h) = c := by
    rcases hm'cases with hm' | hm'
    · rw [hm']
      unfold oddCode
      simp [hcodd]
    · rw [hm']
      have heven : (c+1) % 2 = 0 := even_succ_of_odd hcodd
      unfold oddCode
      simp [heven]
  have hpos' : 0 < approxQ (A+P) (y+c) h := by
    rcases hm'cases with hm' | hm'
    · rw [hm']; exact hcpos
    · rw [hm']; omega
  have he' : 2^h*(y+c) = (A+P)*(oddCode (approxQ (A+P) (y+c) h)) +
      Dw (natToBits h (oddCode (approxQ (A+P) (y+c) h))) := by
    rw [hOddCode]
    dsimp only [P] at hNumer
    rw [hNumer]
  exact ⟨⟨hpos', he'⟩, hOddCode⟩

end RumorH1.FirstHit
