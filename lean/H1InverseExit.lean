import H1ExitTransition

/-!
# A177356 H1 — round 18: necessary and sufficient inverse-exit criterion

This file proves the backward reconstruction criterion of round 18 under
the `Covered` hypothesis, and records the relation `2^D x = z + W_D`.
-/
namespace RumorH1.InverseExit
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.MatchBounds
  RumorH1.ExitRecurrence RumorH1.ExitTransition

def weight (t : Nat) (q : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * weight t q n + q n * (t + n + 1)

def Covered (q : Nat → Nat) (D s : Nat) : Prop :=
  ∀ n, 1 ≤ n → n < D →
    q n = 1 → q (n + 1) = 1 → q (n + 2) = 1 →
    s ≤ n ∧ ∀ h, s ≤ h → h < n → q h = 1

def Realizes (t D z : Nat) (q : Nat → Nat) (x : Nat) : Prop :=
  1 ≤ x ∧ x ≤ t ∧ run t x D = z ∧
  ∀ n, n < D → digit t x n = q n

private theorem run_digit_step {t x i : Nat} (hx : x ≤ t) :
    run t x (i + 1) = 2 * run t x i - digit t x i * (t + i + 1) := by
  have hz := run_le_layer hx i
  have hb := RumorH1.Bits.step (t + i) (run t x i) hz
  have hrun : run t x (i + 1) = run (t + i) (run t x i) 1 := run_add t x i 1
  rw [hrun, run_one, ← hb.2]
  rfl

private theorem run_digit_step_int {t x i : Nat} (hx : x ≤ t) :
    (run t x (i + 1) : Int) =
      2 * (run t x i : Int) -
        (digit t x i : Int) * ((t + i + 1 : Nat) : Int) := by
  have hz := run_le_layer hx i
  have hb := RumorH1.Bits.step (t + i) (run t x i) hz
  have hstep : run t x (i + 1) =
      2 * run t x i - bit (t + i) (run t x i) * (t + i + 1) := by
    simpa [digit] using run_digit_step (i := i) hx
  have hI := congrArg (fun n : Nat => (n : Int)) hstep
  rw [Int.natCast_sub hb.1] at hI
  rw [Int.natCast_mul] at hI
  rw [Int.natCast_mul] at hI
  simpa [digit] using hI

theorem realizes_eq {t D z x : Nat} {q : Nat → Nat}
    (h : Realizes t D z q x) :
    2^D * x = z + weight t q D := by
  rcases h with ⟨hx1, hxt, hrunD, hq⟩
  have hmain : ∀ n ≤ D, 2^n * x = run t x n + weight t q n := by
    intro n hn
    induction n with
    | zero => simp [weight, run]
    | succ n ih =>
      have hnD : n < D := by omega
      have hprev := ih (by omega)
      have hstep := run_digit_step_int (i := n) hxt
      have hq_n : digit t x n = q n := hq n hnD
      rw [hq_n] at hstep
      have hweight : weight t q (n + 1) =
          2 * weight t q n + q n * (t + n + 1) := rfl
      have hpow : 2^(n + 1) = 2^n * 2 := Nat.pow_succ _ _
      have hprevI : ((2^n * x : Nat) : Int) =
          (run t x n : Int) + (weight t q n : Int) := by
        exact_mod_cast hprev
      have hweightI : (weight t q (n + 1) : Int) =
          2 * (weight t q n : Int) + (q n : Int) * ((t+n+1:Nat):Int) := by
        exact_mod_cast hweight
      have hstep' : (run t x (n + 1) : Int) =
          2 * (run t x n : Int) - (q n : Int) * ((t+n+1:Nat):Int) := by
        simpa [hq_n] using hstep
      have hnextI : ((2^(n + 1) * x : Nat) : Int) =
          (run t x (n + 1) : Int) + (weight t q (n + 1) : Int) := by
        have hmul : 2^(n + 1) * x = 2 * (2^n * x) := by
          rw [hpow, Nat.mul_assoc, Nat.mul_left_comm]
        rw [hmul, Int.natCast_mul, hprevI, hweightI]
        omega
      exact_mod_cast hnextI
  have hD := hmain D (Nat.le_refl D)
  rw [hrunD] at hD
  exact hD

private theorem realizes_weight {t D z x : Nat} {q : Nat → Nat}
    (h : Realizes t D z q x) {n : Nat} (hn : n ≤ D) :
    2^n * x = run t x n + weight t q n := by
  rcases h with ⟨hx1, hxt, hrunD, hq⟩
  induction n with
  | zero => simp [weight, run]
  | succ n ih =>
    have hnD : n < D := by omega
    have hprev := ih (by omega)
    have hstep := run_digit_step_int (i := n) hxt
    have hq_n : digit t x n = q n := hq n hnD
    rw [hq_n] at hstep
    have hweight : weight t q (n + 1) =
        2 * weight t q n + q n * (t + n + 1) := rfl
    have hpow : 2^(n + 1) = 2^n * 2 := Nat.pow_succ _ _
    have hprevI : ((2^n * x : Nat) : Int) =
        (run t x n : Int) + (weight t q n : Int) := by
      exact_mod_cast hprev
    have hweightI : (weight t q (n + 1) : Int) =
        2 * (weight t q n : Int) + (q n : Int) * ((t+n+1:Nat):Int) := by
      exact_mod_cast hweight
    have hstep' : (run t x (n + 1) : Int) =
        2 * (run t x n : Int) - (q n : Int) * ((t+n+1:Nat):Int) := by
      simpa [hq_n] using hstep
    have hnextI : ((2^(n + 1) * x : Nat) : Int) =
        (run t x (n + 1) : Int) + (weight t q (n + 1) : Int) := by
      have hmul : 2^(n + 1) * x = 2 * (2^n * x) := by
        rw [hpow, Nat.mul_assoc, Nat.mul_left_comm]
      rw [hmul, Int.natCast_mul, hprevI, hweightI]
      omega
    exact_mod_cast hnextI

private theorem weight_step_ge (t : Nat) (q : Nat → Nat) (n : Nat) :
    2 * weight t q n ≤ weight t q (n + 1) := by
  rw [weight]
  omega

private theorem weight_ge_pow (t : Nat) (q : Nat → Nat) :
    ∀ n d, 2^d * weight t q n ≤ weight t q (n + d) := by
  intro n d
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have h1 := weight_step_ge t q n
    have h2 := ih (n + 1)
    have hpow : 2^(d + 1) * weight t q n =
        2^d * (2 * weight t q n) := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    calc
      2^(d + 1) * weight t q n
          = 2^d * (2 * weight t q n) := hpow
      _ ≤ 2^d * weight t q (n + 1) := Nat.mul_le_mul_left _ h1
      _ ≤ weight t q ((n + 1) + d) := h2
      _ = weight t q (n + (d + 1)) := by congr 1; omega

private theorem quotient_bit_eq {t n v vnext qv : Nat}
    (hvn : vnext < t + n + 1) (hq : qv ≤ 1)
    (hrec : 2 * v = vnext + qv * (t + n + 1)) :
    qv = bit (t + n) v := by
  rcases (by omega : qv = 0 ∨ qv = 1) with hq0 | hq1
  · subst qv
    simp at hrec
    have hlt : 2 * v < t + n + 1 := by omega
    simp [bit, hlt]
  · subst qv
    simp at hrec
    have hge : ¬ 2 * v < t + n + 1 := by omega
    simp [bit, hge]

private theorem exists_maximal_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, k < t → t ≤ M → ¬ P t := by
  induction M with
  | zero =>
    rcases h with ⟨k, hk0, hP⟩
    have hk : k = 0 := by omega
    subst k
    exact ⟨0, by omega, hP, by intro t ht _; omega⟩
  | succ M ih =>
    by_cases hlast : P (M + 1)
    · exact ⟨M + 1, by omega, hlast, by intro t ht _; omega⟩
    · have hexprev : ∃ k, k ≤ M ∧ P k := by
        rcases h with ⟨k, hk, hP⟩
        have hne : k ≠ M + 1 := by
          intro hkEq
          subst hkEq
          exact hlast hP
        exact ⟨k, by omega, hP⟩
      rcases ih hexprev with ⟨k, hkM, hP, hmax⟩
      refine ⟨k, by omega, hP, ?_⟩
      intro t hkt htM
      by_cases htlast : t = M + 1
      · subst t
        exact hlast
      · exact hmax t hkt (by omega)

private theorem realizes_necessary {t D z s : Nat} {q : Nat → Nat}
    (hs1 : 1 ≤ s) (hsD : s ≤ D)
    (h : ∃ x, Realizes t D z q x) :
    2^D ∣ (z + weight t q D) ∧
      z + weight t q D < 2^(D-s) * (t+s+weight t q s) := by
  rcases h with ⟨x, hx⟩
  have heq := realizes_eq hx
  have hident := realizes_weight hx hsD
  have hrunlt := RumorH1.SmallResidue.run_lt_layer (t := t) (x := x) (k := s)
    (by omega)
  have hlt : 2^s * x < t + s + weight t q s := by omega
  have hpowD : 2^D = 2^(D-s) * 2^s := by
    calc 2^D = 2^((D-s) + s) := congrArg (fun k => 2^k) (by omega)
      _ = 2^(D-s) * 2^s := Nat.pow_add _ _ _
  constructor
  · exact ⟨x, heq.symm⟩
  · have hN : z + weight t q D = 2^D * x := heq.symm
    rw [hN, hpowD, Nat.mul_assoc]
    exact (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0 < 2))).mpr hlt

private theorem criterion_sufficient {t D z s : Nat} {q : Nat → Nat}
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hz : 1 ≤ z) (hzT : z < t + D)
    (hb : ∀ n, n < D → q n ≤ 1)
    (hend : q D = bit (t + D) z) (htail : q (D + 1) = q D)
    (hc : Covered q D s)
    (hdiv : 2^D ∣ z + weight t q D)
    (hbound : z + weight t q D < 2^(D-s) * (t+s+weight t q s)) :
    ∃ x, Realizes t D z q x := by
  rcases hdiv with ⟨x, hxN⟩
  let v : Nat → Nat := fun n => 2^n * x - weight t q n
  have hWD_lt : weight t q D < 2^D * x := by omega
  have hWlt : ∀ n ≤ D, weight t q n < 2^n * x := by
    intro n hn
    have hge := weight_ge_pow t q n (D - n)
    have hnD : n + (D - n) = D := by omega
    rw [hnD] at hge
    have hpowD2 : 2^D = 2^(D-n) * 2^n := by
      calc 2^D = 2^((D-n) + n) := congrArg (fun k => 2^k) (by omega)
        _ = 2^(D-n) * 2^n := Nat.pow_add _ _ _
    have haux : 2^(D-n) * weight t q n < 2^(D-n) * (2^n * x) := by
      calc
        2^(D-n) * weight t q n ≤ weight t q D := hge
        _ < 2^D * x := hWD_lt
        _ = (2^(D-n) * 2^n) * x := by rw [← hpowD2]
        _ = 2^(D-n) * (2^n * x) := by rw [Nat.mul_assoc]
    exact Nat.lt_of_mul_lt_mul_left haux
  have hvadd : ∀ n ≤ D, v n + weight t q n = 2^n * x := by
    intro n hn
    have h := hWlt n hn
    dsimp only [v]
    omega
  have hvD : v D = z := by
    have h := hvadd D (Nat.le_refl D)
    have h2 : v D + weight t q D = z + weight t q D := h.trans hxN.symm
    omega
  have hrec : ∀ n < D, 2 * v n = v (n + 1) + q n * (t + n + 1) := by
    intro n hn
    have hvn := hvadd n (by omega)
    have hvn1 := hvadd (n + 1) (by omega)
    have hWstep : weight t q (n + 1) =
        2 * weight t q n + q n * (t + n + 1) := rfl
    have hpow2 : 2^(n + 1) * x = 2 * (2^n * x) := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm]
    rw [hpow2] at hvn1
    rw [hWstep] at hvn1
    omega
  have hvs : v s < t + s := by
    have hb' : 2^D * x < 2^(D-s) * (t + s + weight t q s) := by
      rwa [hxN] at hbound
    have hpowD : 2^D = 2^(D-s) * 2^s := by
      calc 2^D = 2^((D-s) + s) := congrArg (fun k => 2^k) (by omega)
        _ = 2^(D-s) * 2^s := Nat.pow_add _ _ _
    rw [hpowD, Nat.mul_assoc] at hb'
    have hlt : 2^s * x < t + s + weight t q s :=
      (Nat.mul_lt_mul_left (Nat.pow_pos (by decide : 0 < 2))).mp hb'
    have hsadd := hvadd s hsD
    omega

  have halllegal : ∀ n, 1 ≤ n → n < D → v n < t + n := by
    apply Classical.byContradiction
    intro hnot
    have hexIllegal : ∃ n, 1 ≤ n ∧ n < D ∧ t + n ≤ v n := by
      apply Classical.byContradiction
      intro hnone
      apply hnot
      intro n hn1 hnD
      apply Classical.byContradiction
      intro hge
      exact hnone ⟨n, hn1, hnD, by omega⟩
    have hexLe : ∃ n, n ≤ D - 1 ∧ (1 ≤ n ∧ t + n ≤ v n) := by
      rcases hexIllegal with ⟨n, hn1, hnD, hle⟩
      exact ⟨n, by omega, hn1, hle⟩
    rcases exists_maximal_le (P := fun n => 1 ≤ n ∧ t + n ≤ v n) (M := D - 1)
        hexLe with
      ⟨n, hnM, hnP, hmax⟩
    have hn1 : 1 ≤ n := hnP.1
    have hnviol : t + n ≤ v n := hnP.2
    have hnD : n < D := by omega
    have hlegal_after : ∀ l, n < l → l ≤ D → v l < t + l := by
      intro l hnl hlD
      by_cases hlEq : l = D
      · subst l
        rw [hvD]
        exact hzT
      · have hlDlt : l < D := by omega
        have hl1 : 1 ≤ l := by omega
        have hnotP := hmax l hnl (by omega)
        have hge : ¬ t + l ≤ v l := by
          intro hle
          exact hnotP ⟨hl1, hle⟩
        omega
    have hnext_lt : v (n + 1) < t + n + 1 := by
      have h := hlegal_after (n + 1) (by omega) (by omega)
      have hidx : t + (n + 1) = t + n + 1 := by omega
      rwa [hidx] at h
    have hqle : q n ≤ 1 := hb n hnD
    have hrecn := hrec n hnD
    have hqn_eq : q n = 1 := by
      rcases (by omega : q n = 0 ∨ q n = 1) with hq0 | hq1
      · rw [hq0] at hrecn
        simp at hrecn
        omega
      · exact hq1
    rw [hqn_eq] at hrecn
    simp at hrecn
    have hvn_eq : v n = t + n := by omega
    have hvnext_eq : v (n + 1) = t + n - 1 := by omega
    have hdig_all : ∀ l, n < l → l ≤ D → q l = bit (t + l) (v l) := by
      intro l hnl hlD
      by_cases hlEq : l = D
      · subst l
        rw [hvD]
        exact hend
      · have hlDlt : l < D := by omega
        have hleg_next : v (l + 1) < t + l + 1 := by
          have h := hlegal_after (l + 1) (by omega) (by omega)
          have hidx : t + (l + 1) = t + l + 1 := by omega
          rwa [hidx] at h
        have hlqle : q l ≤ 1 := hb l hlDlt
        have hlr := hrec l hlDlt
        exact quotient_bit_eq hleg_next hlqle hlr
    have hq_n1 : q (n + 1) = 1 := by
      have hd := hdig_all (n + 1) (by omega) (by omega)
      rw [hd, hvnext_eq]
      unfold bit
      have hcond : ¬ (2 * (t + n - 1) < t + (n + 1) + 1) := by omega
      simp [hcond]
    have hq_n2 : q (n + 2) = 1 := by
      by_cases hle : n + 2 ≤ D
      · have hrec1 := hrec (n + 1) (by omega)
        rw [hq_n1] at hrec1
        simp at hrec1
        have hidx1 : (n + 1) + 1 = n + 2 := by omega
        have hidx2 : t + (n + 1) + 1 = t + n + 2 := by omega
        rw [hidx1, hidx2] at hrec1
        have hv2 : v (n + 2) = t + n - 4 := by omega
        have hd := hdig_all (n + 2) (by omega) hle
        rw [hd, hv2]
        unfold bit
        have hcond : ¬ (2 * (t + n - 4) < t + (n + 2) + 1) := by omega
        simp [hcond]
      · have hEq : n + 2 = D + 1 := by omega
        rw [hEq, htail]
        have hEqn1 : n + 1 = D := by omega
        rwa [← hEqn1]
    have hcovn := hc n hn1 hnD hqn_eq hq_n1 hq_n2
    have hsn : s ≤ n := hcovn.1
    have hqone : ∀ h, s ≤ h → h < n → q h = 1 := hcovn.2
    have hvrange : ∀ d, s + d ≤ n → v (s + d) < t + (s + d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simpa using hvs
      | succ d ih =>
        intro hle
        have hprev_le : s + d < n := by omega
        have hprev := ih (by omega)
        have hqhd : q (s + d) = 1 := hqone (s + d) (by omega) hprev_le
        have hr := hrec (s + d) (by omega)
        rw [hqhd] at hr
        simp at hr
        have hsucc : s + (d + 1) = s + d + 1 := by omega
        rw [hsucc]
        have hgoalEq : t + (s + d + 1) = t + (s + d) + 1 := by omega
        rw [hgoalEq]
        omega
    have hdn := hvrange (n - s) (by omega)
    have hidx : s + (n - s) = n := by omega
    rw [hidx] at hdn
    omega

  have hxpos : 1 ≤ x := by
    apply Nat.pos_of_ne_zero
    intro hx0
    rw [hx0] at hxN
    simp at hxN
    omega
  have hxle : x ≤ t := by
    have hDpos : 0 < D := by omega
    have hq0le : q 0 ≤ 1 := hb 0 hDpos
    have hrec0 := hrec 0 hDpos
    have hv0 : v 0 = x := by dsimp only [v, weight]; simp
    rw [hv0] at hrec0
    have hv1lt : v 1 < t + 1 := by
      by_cases hD1 : D = 1
      · have hvDz := hvD
        rw [hD1] at hvDz
        rw [hvDz]
        have hT : t + 1 = t + D := by omega
        rw [hT]
        exact hzT
      · have hDgt : 1 < D := by omega
        have h := halllegal 1 (by omega) hDgt
        simpa [Nat.add_assoc] using h
    rcases (by omega : q 0 = 0 ∨ q 0 = 1) with hq0 | hq0
    · rw [hq0] at hrec0
      simp at hrec0
      omega
    · rw [hq0] at hrec0
      simp at hrec0
      omega
  have hrun_v : ∀ n ≤ D, run t x n = v n := by
    intro n hn
    induction n with
    | zero =>
      dsimp only [v, weight]
      simp [run]
    | succ n ih =>
      have hnD : n < D := by omega
      have hprev := ih (by omega)
      have hrecn := hrec n hnD
      have hvnext_lt : v (n + 1) < t + n + 1 := by
        by_cases hcase : n + 1 = D
        · rw [hcase]
          have hT : t + n + 1 = t + D := by omega
          rw [hT]
          rw [hvD]
          exact hzT
        · have h := halllegal (n + 1) (by omega) (by omega)
          have hidx : t + (n + 1) = t + n + 1 := by omega
          rwa [hidx] at h
      have hqle := hb n hnD
      change (2 * run t x n) % (t + n + 1) = v (n + 1)
      rw [hprev, hrecn]
      rcases (by omega : q n = 0 ∨ q n = 1) with hq0 | hq1
      · rw [hq0]
        simp
        exact hvnext_lt
      · rw [hq1]
        simp
        exact hvnext_lt
  have hzd : run t x D = z := by
    have h := hrun_v D (Nat.le_refl D)
    rwa [hvD] at h
  have hdigits : ∀ n < D, digit t x n = q n := by
    intro n hn
    have hrun_n := hrun_v n (by omega)
    have hrecn := hrec n hn
    have hvnext_lt : v (n + 1) < t + n + 1 := by
      by_cases hcase : n + 1 = D
      · rw [hcase]
        have hT : t + n + 1 = t + D := by omega
        rw [hT]
        rw [hvD]
        exact hzT
      · have h := halllegal (n + 1) (by omega) (by omega)
        have hidx : t + (n + 1) = t + n + 1 := by omega
        rwa [hidx] at h
    have hqle := hb n hn
    have hbit := quotient_bit_eq hvnext_lt hqle hrecn
    rw [hbit]
    dsimp only [digit]
    rw [hrun_n]
  exact ⟨x, hxpos, hxle, hzd, hdigits⟩

theorem one_check_iff {t D z s : Nat} {q : Nat → Nat}
    (ht : 10 ≤ t) (hs : 1 ≤ s) (hsD : s ≤ D)
    (hz : 1 ≤ z) (hzT : z < t + D)
    (hb : ∀ n, n < D → q n ≤ 1)
    (hend : q D = bit (t+D) z) (htail : q (D+1) = q D)
    (hc : Covered q D s) :
    (∃ x, Realizes t D z q x) ↔
    2^D ∣ (z + weight t q D) ∧
    z + weight t q D < 2^(D-s) * (t+s+weight t q s) := by
  constructor
  · exact realizes_necessary hs hsD
  · rintro ⟨hdiv, hbound⟩
    exact criterion_sufficient ht hs hsD hz hzT hb hend htail hc hdiv hbound

def changeBit (q : Nat → Nat) (n : Nat) : Nat :=
  if q n = q (n + 1) then 0 else 1

private theorem changeBit_eq_zero_iff (q : Nat → Nat) (n : Nat) :
    changeBit q n = 0 ↔ q n = q (n + 1) := by
  unfold changeBit
  by_cases h : q n = q (n + 1)
  · simp [h]
  · simp [h]

def QShape (q : Nat → Nat) (D a m k : Nat) : Prop :=
  1 ≤ a ∧ ¬ (a = 2 ∧ m = 0) ∧ D = 1 + a + m + 3*k ∧
  changeBit q 0 = 0 ∧
  (∀ n < a, changeBit q (1 + n) = 1) ∧
  (∀ n < m, changeBit q (1 + a + n) = 0) ∧
  ∀ n < k, let v := 1 + a + m + 3*n
           changeBit q v = 0 ∧ changeBit q (v + 1) = 1 ∧
             changeBit q (v + 2) = 1

theorem covered_of_shape {q : Nat → Nat} {D a m k : Nat}
    (hshape : QShape q D a m k) (htail : q D = q (D + 1)) :
    Covered q D (1 + a) := by
  rcases hshape with ⟨ha, hpair, hD, h0, hA, hM, hT⟩
  have _ : changeBit q D = 0 := (changeBit_eq_zero_iff q D).mpr htail
  intro n hn1 hnD hqn hqn1 hqn2
  have hbn : changeBit q n = 0 := by
    apply (changeBit_eq_zero_iff q n).mpr
    rw [hqn, hqn1]
  have hbn1 : changeBit q (n + 1) = 0 := by
    apply (changeBit_eq_zero_iff q (n + 1)).mpr
    rw [hqn1, hqn2]
  have hpairpos : 1 + a ≤ n ∧ n < 1 + a + m := by
    constructor
    · apply Classical.byContradiction
      intro hnot
      have hnlt : n < 1 + a := by omega
      let t := n - 1
      have htlt : t < a := by dsimp only [t]; omega
      have hidx : 1 + t = n := by dsimp only [t]; omega
      have hAt := hA t htlt
      rw [hidx] at hAt
      omega
    · apply Classical.byContradiction
      intro hnot
      have hnr : 1 + a + m ≤ n := by omega
      have hnD' : n < 1 + a + m + 3*k := by omega
      let r := 1 + a + m
      let d := n - r
      have hdlt : d < 3*k := by dsimp only [d, r]; omega
      let t := d / 3
      let v := d % 3
      have hdec : 3*t + v = d := by
        dsimp only [t, v]
        exact Nat.div_add_mod d 3
      have hvlt : v < 3 := by
        dsimp only [v]
        exact Nat.mod_lt d (by decide : 0 < 3)
      have htlt : t < k := by omega
      have hTt := hT t htlt
      dsimp only at hTt
      have hEq_n : n = 1 + a + m + 3*t + v := by
        dsimp only [d, r] at hdec
        omega
      have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases hv3 with hv0 | hv1 | hv2
      · subst v
        have hnEq : n = 1 + a + m + 3*t := by omega
        have hnext1 : changeBit q (1 + a + m + 3*t + 1) = 1 := hTt.2.1
        rw [hnEq] at hbn1
        omega
      · subst v
        have hnEq : n = 1 + a + m + 3*t + 1 := by omega
        have hcur1 : changeBit q (1 + a + m + 3*t + 1) = 1 := hTt.2.1
        rw [hnEq] at hbn
        omega
      · subst v
        have hnEq : n = 1 + a + m + 3*t + 2 := by omega
        have hcur2 : changeBit q (1 + a + m + 3*t + 2) = 1 := hTt.2.2
        rw [hnEq] at hbn
        omega
  have hsn : 1 + a ≤ n := hpairpos.1
  refine ⟨hsn, ?_⟩
  have hstep : ∀ l, 1 + a ≤ l → l < n → q l = q (l + 1) := by
    intro l hsl hln
    let t := l - (1 + a)
    have htlt : t < m := by dsimp only [t]; omega
    have hMt := hM t htlt
    have hidx : 1 + a + t = l := by dsimp only [t]; omega
    rw [hidx] at hMt
    exact (changeBit_eq_zero_iff q l).mp hMt
  have hchain : ∀ d, 1 + a + d ≤ n → q (1 + a + d) = q (1 + a) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp
    | succ d ih =>
      intro hle
      have hprev := ih (by omega)
      have hst := hstep (1 + a + d) (by omega) (by omega)
      have hidx : 1 + a + (d + 1) = 1 + a + d + 1 := by omega
      rw [hidx]
      exact hst.symm.trans hprev
  have hqs_eq : q (1 + a) = q n := by
    have h := hchain (n - (1 + a)) (by omega)
    have hidx : 1 + a + (n - (1 + a)) = n := by omega
    rw [hidx] at h
    exact h.symm
  have hqs : q (1 + a) = 1 := by
    rw [hqs_eq]
    exact hqn
  intro h hsh hhn
  have hd := hchain (h - (1 + a)) (by omega)
  have hidx : 1 + a + (h - (1 + a)) = h := by omega
  rw [hidx] at hd
  rw [hd, hqs]

theorem one_check_iff_of_shape {t D z a m k : Nat} {q : Nat → Nat}
    (ht : 10 ≤ t)
    (hz : 1 ≤ z) (hzT : z < t + D)
    (hb : ∀ n, n < D → q n ≤ 1)
    (hend : q D = bit (t+D) z) (htail : q (D+1) = q D)
    (hshape : QShape q D a m k) :
    (∃ x, Realizes t D z q x) ↔
    2^D ∣ (z + weight t q D) ∧
    z + weight t q D < 2^(D-a-1) * (t+(a+1)+weight t q (a+1)) := by
  have hshape' := hshape
  rcases hshape with ⟨ha, _, hD, _⟩
  have hs : 1 ≤ 1 + a := by omega
  have hsD : 1 + a ≤ D := by omega
  have hcov : Covered q D (1 + a) := covered_of_shape hshape' htail.symm
  have h := one_check_iff (t := t) (D := D) (z := z) (s := 1 + a)
    (q := q) ht hs hsD hz hzT hb hend htail hcov
  have hDsub : D - a - 1 = D - (1 + a) := by omega
  have htadd : t + (a + 1) = t + (1 + a) := by omega
  have hidx : a + 1 = 1 + a := by omega
  rw [hDsub, htadd, hidx]
  exact h

private theorem flip_digit_shift (u x i n : Nat) :
    ExitTransition.flip u x (i + n) =
      changeBit (fun k => digit u x (i + k)) n := by
  unfold ExitTransition.flip changeBit
  have hidx : i + n + 1 = i + (n + 1) := by omega
  rw [hidx]

theorem qshape_of_shape {u x i j a m k : Nat}
    (h : Shape u x i j a m k) :
    QShape (fun n => digit u x (i + n)) (j - i) a m k := by
  rcases h with ⟨ha, hpair, hj, hi0, hA, hM, hT⟩
  unfold QShape
  refine ⟨ha, hpair, by omega, ?_, ?_, ?_, ?_⟩
  · have hh := flip_digit_shift u x i 0
    have hidx : i + 0 = i := by omega
    rw [hidx] at hh
    rw [← hh]
    exact hi0
  · intro n hn
    have hh := flip_digit_shift u x i (1 + n)
    have hidx : i + (1 + n) = i + 1 + n := by omega
    rw [hidx] at hh
    rw [← hh]
    exact hA n hn
  · intro n hn
    have hh := flip_digit_shift u x i (1 + a + n)
    have hidx : i + (1 + a + n) = i + 1 + a + n := by omega
    rw [hidx] at hh
    rw [← hh]
    exact hM n hn
  · intro n hn
    have hh0 := flip_digit_shift u x i (1 + a + m + 3*n)
    have hh1 := flip_digit_shift u x i (1 + a + m + 3*n + 1)
    have hh2 := flip_digit_shift u x i (1 + a + m + 3*n + 2)
    have hidx0 : i + (1 + a + m + 3*n) = i + 1 + a + m + 3*n := by omega
    have hidx1 : i + (1 + a + m + 3*n + 1) = i + 1 + a + m + 3*n + 1 := by omega
    have hidx2 : i + (1 + a + m + 3*n + 2) = i + 1 + a + m + 3*n + 2 := by omega
    rw [hidx0] at hh0
    rw [hidx1] at hh1
    rw [hidx2] at hh2
    have ht := hT n hn
    dsimp only at ht
    change changeBit (fun k => digit u x (i + k)) (1 + a + m + 3*n) = 0 ∧
      changeBit (fun k => digit u x (i + k)) (1 + a + m + 3*n + 1) = 1 ∧
      changeBit (fun k => digit u x (i + k)) (1 + a + m + 3*n + 2) = 1
    rw [← hh0, ← hh1, ← hh2]
    exact ht

end RumorH1.InverseExit
