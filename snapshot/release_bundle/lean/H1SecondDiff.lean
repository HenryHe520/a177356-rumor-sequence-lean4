import H1SmallResidue

/-!
# A177356 H1 — round 15: second-difference bounds

This file formalizes the all-lag second-difference doubling, the relation
between the initial second difference and `ew`, nonvanishing of `ew` for
genuine quotient words, and the resulting quantitative Dearden–Metzger
bounds (Theorem 4 of the round-13 notes).
-/
namespace RumorH1.SecondDiff
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.MatchBounds
  RumorH1.SmallResidue

/-! ## Module A: second-difference doubling and first bounds -/

def delta (u x p j : Nat) : Int :=
  (run u x (2 * p + j) : Int) - 2 * (run u x (p + j) : Int) +
    (run u x j : Int)

/-- The quotient bit at time `k` agrees with the bit `p` steps later whenever
the two length-`L` words agree. -/
private theorem bit_at_eq_of_bits_eq {t1 x1 t2 x2 L k : Nat} (hk : k < L)
    (h : bits t1 x1 L = bits t2 x2 L) :
    bit (t1 + k) (run t1 x1 k) = bit (t2 + k) (run t2 x2 k) := by
  have hpref : bits t1 x1 (k + 1) = bits t2 x2 (k + 1) := by
    apply bits_prefix_eq (t1 := t1) (x1 := x1) (t2 := t2) (x2 := x2)
      (k := k + 1) (n := L)
    omega
    exact h
  have hs1 := bits_suffix t1 x1 k 1
  have hs2 := bits_suffix t2 x2 k 1
  have hdrop := congrArg (fun l : List Nat => l.drop k) hpref
  rw [← hs1, ← hs2] at hdrop
  simpa [bits] using hdrop

/-- One concrete step written with the leading quotient bit. -/
private theorem run_succ_bit {t x : Nat} (hx : x ≤ t) :
    run t x 1 = 2 * x - bit t x * (t + 1) := by
  have hs := RumorH1.Bits.step t x hx
  rw [run_one, ← hs.2]
  rfl

theorem second_diff_step {u x p L j : Nat}
    (hxu : x ≤ u) (hj : j + p + 1 ≤ L)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    delta u x p (j + 1) = 2 * delta u x p j := by
  have hbit_k : ∀ k, k < L →
      bit (u + k) (run u x k) = bit (u + (p + k)) (run u x (p + k)) := by
    intro k hk
    have hb := bit_at_eq_of_bits_eq (t1 := u) (x1 := x)
      (t2 := u + p) (x2 := run u x p) (L := L) (k := k) hk heq
    rw [show (u + p) + k = u + (p + k) by omega, ← run_add u x p k] at hb
    exact hb
  have hstepI : ∀ k,
      (run u x (k + 1) : Int) =
        2 * (run u x k : Int) -
          (bit (u + k) (run u x k) : Int) * ((u + k + 1 : Nat) : Int) := by
    intro k
    have hk := run_le_layer hxu k
    have hb := RumorH1.Bits.step (u + k) (run u x k) hk
    have hnat : run u x (k + 1) =
        2 * run u x k - bit (u + k) (run u x k) * (u + k + 1) := by
      rw [run_add u x k 1]
      exact run_succ_bit hk
    have hI := congrArg (fun n : Nat => (n : Int)) hnat
    rw [Int.natCast_sub hb.1] at hI
    rw [Int.natCast_mul] at hI
    rw [Int.natCast_mul] at hI
    simpa using hI
  have hs0 := hstepI j
  have hs1 := hstepI (p + j)
  have hs2 := hstepI (2 * p + j)
  have hbj : bit (u + j) (run u x j) =
      bit (u + (p + j)) (run u x (p + j)) :=
    hbit_k j (by omega)
  have hbjp : bit (u + (p + j)) (run u x (p + j)) =
      bit (u + (2 * p + j)) (run u x (2 * p + j)) := by
    have hb := hbit_k (p + j) (by omega)
    rw [show p + (p + j) = 2 * p + j by omega] at hb
    exact hb
  unfold delta
  rw [show 2 * p + (j + 1) = 2 * p + j + 1 by omega,
    show p + (j + 1) = p + j + 1 by omega]
  rw [hs2, hs1, hs0, ← hbjp, ← hbj]
  grind

theorem second_diff_pow {u x p L j : Nat}
    (hxu : x ≤ u) (hj : j ≤ L - p)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    delta u x p j = ((2 ^ j : Nat) : Int) * delta u x p 0 := by
  induction j with
  | zero => simp [delta]
  | succ j ih =>
    have hj' : j ≤ L - p := by omega
    have hstep : j + p + 1 ≤ L := by omega
    rw [second_diff_step hxu hstep heq, ih hj']
    rw [Nat.pow_succ]
    rw [Int.natCast_mul]
    grind

theorem delta0_eq_ew {u x p L : Nat}
    (hxu : x ≤ u) (hpL : p ≤ L)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    delta u x p 0 = ew (bits u x p) u x := by
  have hpref : bits u x p = bits (u + p) (run u x p) p :=
    bits_prefix_eq (t1 := u) (x1 := x) (t2 := u + p)
      (x2 := run u x p) (k := p) (n := L) hpL heq
  have hyle : run u x p ≤ u + p := run_le_layer hxu p
  have hdel := run_diff_affine (t := u) (p := p) (x := x)
    (y := run u x p) (k := p) hxu hyle hpref
  have hz2 : run (u + p) (run u x p) p = run u x (2 * p) := by
    have hr := run_add u x p p
    rw [show p + p = 2 * p by omega] at hr
    exact hr.symm
  have hdiff :
      (run u x (2 * p) : Int) - (run u x p : Int) =
        ((2 ^ p : Nat) : Int) * ((run u x p : Int) - (x : Int)) -
          (p : Int) * ((Cw (bits u x p) : Nat) : Int) := by
    rw [← hz2]
    exact hdel
  have haff := run_affine u x p hxu
  have haffI :
      (run u x p : Int) + ((Cw (bits u x p) : Nat) : Int) * (u : Int) +
          ((Dw (bits u x p) : Nat) : Int) =
        ((2 ^ p : Nat) : Int) * (x : Int) := by
    exact_mod_cast haff
  have hvalNat : hval p + 1 = 2 ^ p := by
    unfold hval
    have hpow : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    omega
  have hvalI : (hval p : Int) + 1 = ((2 ^ p : Nat) : Int) := by
    exact_mod_cast hvalNat
  simp only [delta, ew, bits_len hxu p, run, Nat.add_zero]
  rw [show 2 * p = p + p by omega]
  grind

theorem second_diff_abs_upper {u x p L : Nat} (hp : 1 ≤ p) (hpL : p < L) :
    -(2 * ((u + L : Nat) : Int) - 2) ≤ delta u x p (L - p) ∧
      delta u x p (L - p) ≤ 2 * ((u + L : Nat) : Int) - 2 := by
  have hLpos : 0 < L := by omega
  have hsubpos : 0 < L - p := by omega
  have h1lt := run_lt_layer (t := u) (x := x) (k := p + L) (by omega)
  have h2lt := run_lt_layer (t := u) (x := x) (k := L) hLpos
  have h3lt := run_lt_layer (t := u) (x := x) (k := L - p) hsubpos
  have h1le : run u x (p + L) ≤ u + p + L - 1 := by omega
  have h2le : run u x L ≤ u + L - 1 := by omega
  have h3le : run u x (L - p) ≤ u + L - p - 1 := by omega
  have h1I : (run u x (p + L) : Int) ≤ ((u + p + L - 1 : Nat) : Int) := by
    exact_mod_cast h1le
  have h2I : (run u x L : Int) ≤ ((u + L - 1 : Nat) : Int) := by
    exact_mod_cast h2le
  have h3I : (run u x (L - p) : Int) ≤ ((u + L - p - 1 : Nat) : Int) := by
    exact_mod_cast h3le
  have h0a : (0 : Int) ≤ (run u x (p + L) : Int) := by exact_mod_cast Nat.zero_le _
  have h0b : (0 : Int) ≤ (run u x L : Int) := by exact_mod_cast Nat.zero_le _
  have h0c : (0 : Int) ≤ (run u x (L - p) : Int) := by
    exact_mod_cast Nat.zero_le _
  have hdeq : delta u x p (L - p) =
      (run u x (p + L) : Int) - 2 * (run u x L : Int) +
        (run u x (L - p) : Int) := by
    unfold delta
    rw [show 2 * p + (L - p) = p + L by omega,
      show p + (L - p) = L by omega]
  rw [hdeq]
  constructor <;> omega

/-! ## Module B: concatenation, powers and repeated words -/

theorem Cw_append (w1 w2 : List Nat) :
    Cw (w1 ++ w2) = Cw w1 * 2 ^ w2.length + Cw w2 := by
  induction w1 with
  | nil => simp [Cw]
  | cons q qs ih =>
    simp only [List.cons_append, Cw, List.length_append]
    rw [ih, Nat.pow_add]
    grind

theorem Dw_append (w1 w2 : List Nat) :
    Dw (w1 ++ w2) = Dw w1 * 2 ^ w2.length + Dw w2 + w1.length * Cw w2 := by
  induction w1 with
  | nil => simp [Dw]
  | cons q qs ih =>
    simp only [List.cons_append, Dw, List.length_append, List.length_cons]
    rw [ih, Cw_append, Nat.pow_add]
    grind

def repeatWord (w : List Nat) : Nat → List Nat
  | 0 => []
  | t + 1 => repeatWord w t ++ w

theorem repeatWord_length (w : List Nat) (t : Nat) :
    (repeatWord w t).length = t * w.length := by
  induction t with
  | zero => simp [repeatWord]
  | succ t ih =>
    simp only [repeatWord, List.length_append, ih, Nat.succ_mul]

private theorem repeatWord_mem {w : List Nat} (hw : ∀ q ∈ w, q = 0 ∨ q = 1)
    (t : Nat) : ∀ q ∈ repeatWord w t, q = 0 ∨ q = 1 := by
  induction t with
  | zero =>
    intro q hq
    simp [repeatWord] at hq
  | succ t ih =>
    intro q hq
    rw [repeatWord] at hq
    rcases List.mem_append.mp hq with h | h
    · exact ih q h
    · exact hw q h

theorem hval_add_mul (a b : Nat) :
    hval (a + b) = hval a * 2 ^ b + hval b := by
  unfold hval
  rw [Nat.pow_add]
  have hpowb : 0 < 2 ^ b := Nat.two_pow_pos b
  have h1 : (2 ^ a - 1) * 2 ^ b = 2 ^ a * 2 ^ b - 1 * 2 ^ b :=
    Nat.sub_mul (2 ^ a) 1 (2 ^ b)
  rw [h1]
  rw [Nat.one_mul]
  have hge : 2 ^ b ≤ 2 ^ a * 2 ^ b := by
    have hm := Nat.mul_le_mul_right (2 ^ b) (Nat.one_le_two_pow (n := a))
    simpa using hm
  omega

theorem Cw_repeat_nat (w : List Nat) (t : Nat) :
    hval w.length * Cw (repeatWord w t) =
      hval (t * w.length) * Cw w := by
  induction t with
  | zero => simp [repeatWord, hval, Cw]
  | succ t ih =>
    rw [repeatWord, Cw_append, show (t + 1) * w.length = t * w.length + w.length by
      rw [Nat.succ_mul]]
    rw [hval_add_mul]
    have hpowlen : hval w.length * (Cw (repeatWord w t) * 2 ^ w.length + Cw w) =
        (hval w.length * Cw (repeatWord w t)) * 2 ^ w.length +
          hval w.length * Cw w := by grind
    rw [hpowlen, ih]
    grind

theorem Cw_repeat (w : List Nat) (t : Nat) :
    (hval w.length : Int) * (Cw (repeatWord w t) : Int) =
      (hval (t * w.length) : Int) * (Cw w : Int) := by
  exact_mod_cast Cw_repeat_nat w t

theorem Dw_repeat (w : List Nat) (t : Nat) :
    (hval w.length : Int) ^ 2 * (Dw (repeatWord w t) : Int) =
      (hval (t * w.length) : Int) *
          ((hval w.length : Int) * (Dw w : Int) +
            (w.length : Int) * (Cw w : Int)) -
        ((t * w.length : Nat) : Int) * (hval w.length : Int) *
          (Cw w : Int) := by
  let l := w.length
  let s : Int := (hval l : Int)
  let C : Int := (Cw w : Int)
  let D : Int := (Dw w : Int)
  change s ^ 2 * (Dw (repeatWord w t) : Int) =
    (hval (t * l) : Int) * (s * D + (l : Int) * C) -
      ((t * l : Nat) : Int) * s * C
  have hpowI : ((2 ^ l : Nat) : Int) = s + 1 := by
    dsimp only [s]
    have hvalSucc : hval l + 1 = 2 ^ l := by
      unfold hval
      have hp := Nat.one_le_two_pow (n := l)
      omega
    exact_mod_cast hvalSucc.symm
  induction t with
  | zero =>
    simp [repeatWord, Dw, hval, s, l]
  | succ t ih =>
    have hvalStep : (hval ((t + 1) * l) : Int) =
        (hval (t * l) : Int) * (s + 1) + s := by
      have hmul : (t + 1) * l = t * l + l := Nat.succ_mul t l
      have hcast : (hval (t * l + l) : Int) =
          (hval (t * l) : Int) * ((2 ^ l : Nat) : Int) + (hval l : Int) := by
        exact_mod_cast hval_add_mul (t * l) l
      rw [hmul, hcast, hpowI]
    have hrecI : (Dw (repeatWord w (t + 1)) : Int) =
        (Dw (repeatWord w t) : Int) * (s + 1) + D +
          ((t * l : Nat) : Int) * C := by
      have h := Dw_append (repeatWord w t) w
      rw [repeatWord_length] at h
      have hI : (Dw (repeatWord w t ++ w) : Int) =
          (Dw (repeatWord w t) : Int) * ((2 ^ l : Nat) : Int) + D +
            ((t * l : Nat) : Int) * C := by
        dsimp only [l, D, C]
        exact_mod_cast h
      rw [hpowI] at hI
      exact hI
    have htlcast : (((t + 1) * l : Nat) : Int) =
        ((t * l : Nat) : Int) + (l : Int) := by
      rw [Nat.succ_mul, Int.natCast_add]
    rw [hrecI, hvalStep, htlcast]
    have hdist : s ^ 2 *
        ((Dw (repeatWord w t) : Int) * (s + 1) + D +
          ((t * l : Nat) : Int) * C) =
        (s ^ 2 * (Dw (repeatWord w t) : Int)) * (s + 1) + s ^ 2 * D +
          s ^ 2 * (((t * l : Nat) : Int) * C) := by grind
    rw [hdist, ih]
    grind

theorem ew_repeat (w : List Nat) (t u x : Nat) :
    (hval w.length : Int) ^ 2 * ew (repeatWord w t) u x =
      (hval (t * w.length) : Int) ^ 2 * ew w u x := by
  let l := w.length
  let s : Int := (hval l : Int)
  let ht : Int := (hval (t * l) : Int)
  let C : Int := (Cw w : Int)
  let D : Int := (Dw w : Int)
  let Ct : Int := (Cw (repeatWord w t) : Int)
  let Dt : Int := (Dw (repeatWord w t) : Int)
  have hlen : (repeatWord w t).length = t * l := by
    dsimp only [l]
    exact repeatWord_length w t
  have hC : s * Ct = ht * C := by
    dsimp only [s, ht, C, Ct, l]
    exact Cw_repeat w t
  have hD : s ^ 2 * Dt =
      ht * (s * D + (l : Int) * C) - ((t * l : Nat) : Int) * s * C := by
    dsimp only [s, ht, C, D, Dt, l]
    exact Dw_repeat w t
  change s ^ 2 * ew (repeatWord w t) u x = ht ^ 2 * ew w u x
  unfold ew
  dsimp only
  rw [hlen]
  grind

theorem Cw_inj : ∀ {w1 w2 : List Nat},
    w1.length = w2.length →
    (∀ q ∈ w1, q = 0 ∨ q = 1) →
    (∀ q ∈ w2, q = 0 ∨ q = 1) →
    Cw w1 = Cw w2 → w1 = w2 := by
  intro w1
  induction w1 with
  | nil =>
    intro w2 hlen _ _ _
    cases w2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro w2 hlen h1 h2 heq
    cases w2 with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      have ha := h1 a (by simp)
      have hb := h2 b (by simp)
      have htail1 : ∀ q ∈ as, q = 0 ∨ q = 1 := by
        intro q hq
        exact h1 q (by simp [hq])
      have htail2 : ∀ q ∈ bs, q = 0 ∨ q = 1 := by
        intro q hq
        exact h2 q (by simp [hq])
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · subst ha
        subst hb
        have heq' : Cw as = Cw bs := by
          have hh := heq
          simp [Cw] at hh
          exact hh
        have htail := ih hlen' htail1 htail2 heq'
        rw [htail]
      · subst ha
        subst hb
        have hh := heq
        simp [Cw] at hh
        rw [← hlen'] at hh
        have hla := Cw_lt_pow as htail1
        omega
      · subst ha
        subst hb
        have hh := heq
        simp [Cw] at hh
        rw [hlen'] at hh
        have hlb := Cw_lt_pow bs htail2
        omega
      · subst ha
        subst hb
        have heq' : Cw as = Cw bs := by
          have hh := heq
          simp [Cw] at hh
          rw [← hlen'] at hh
          omega
        have htail := ih hlen' htail1 htail2 heq'
        rw [htail]

def natToBits : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => natToBits k (n / 2) ++ [n % 2]

theorem natToBits_length (k n : Nat) : (natToBits k n).length = k := by
  induction k generalizing n with
  | zero => simp [natToBits]
  | succ k ih =>
    simp [natToBits, ih]

theorem natToBits_mem (k n : Nat) :
    ∀ q ∈ natToBits k n, q = 0 ∨ q = 1 := by
  induction k generalizing n with
  | zero => simp [natToBits]
  | succ k ih =>
    intro q hq
    rw [natToBits] at hq
    rcases List.mem_append.mp hq with hleft | hright
    · exact ih (n / 2) q hleft
    · simp at hright
      subst hright
      have hm := Nat.mod_lt n (by decide : 0 < 2)
      omega

theorem Cw_natToBits (k n : Nat) (h : n < 2 ^ k) :
    Cw (natToBits k n) = n := by
  induction k generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0
    simp [natToBits, Cw]
  | succ k ih =>
    have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hdm := Nat.div_add_mod n 2
    have hmod := Nat.mod_lt n (by decide : 0 < 2)
    have hn2 : n / 2 < 2 ^ k := by omega
    have hrec := ih (n / 2) hn2
    rw [natToBits, Cw_append]
    simp only [hrec, List.length_cons, List.length_nil]
    simp [Cw]
    omega

theorem Dw_all_zero (w : List Nat) (h : ∀ q ∈ w, q = 0) :
    Cw w = 0 ∧ Dw w = 0 := by
  induction w with
  | nil => simp [Cw, Dw]
  | cons q qs ih =>
    have hq := h q (by simp)
    have hqs : ∀ z ∈ qs, z = 0 := by
      intro z hz
      exact h z (by simp [hz])
    obtain ⟨hc, hd⟩ := ih hqs
    subst hq
    simp [Cw, Dw, hc, hd]

theorem Dw_all_one (w : List Nat) (h : ∀ q ∈ w, q = 1) :
    Cw w = 2 ^ w.length - 1 ∧
      Dw w + w.length = 2 * (2 ^ w.length - 1) := by
  induction w with
  | nil => simp [Cw, Dw]
  | cons q qs ih =>
    have hq := h q (by simp)
    have hqs : ∀ z ∈ qs, z = 1 := by
      intro z hz
      exact h z (by simp [hz])
    obtain ⟨hc, hd⟩ := ih hqs
    subst hq
    constructor
    · simp only [Cw, List.length_cons]
      rw [hc, Nat.pow_succ]
      have hp := Nat.one_le_two_pow (n := qs.length)
      omega
    · simp only [Dw, List.length_cons]
      rw [hc]
      have hp := Nat.one_le_two_pow (n := qs.length)
      have h2p : 2 ^ (qs.length + 1) = 2 ^ qs.length * 2 := Nat.pow_succ _ _
      omega

private theorem coprime_two_of_odd {B : Nat} (hodd : B % 2 = 1) :
    Nat.Coprime B 2 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hBpos : 0 < B := by omega
  have hgpos : 0 < Nat.gcd B 2 := Nat.gcd_pos_of_pos_left (m := B) 2 hBpos
  have hgle : Nat.gcd B 2 ≤ 2 := Nat.gcd_le_right B (by decide : 0 < 2)
  have hne2 : Nat.gcd B 2 ≠ 2 := by
    intro hg
    have hgdvd : Nat.gcd B 2 ∣ B := Nat.gcd_dvd_left B 2
    rw [hg] at hgdvd
    have hmod := (Nat.dvd_iff_mod_eq_zero).mp hgdvd
    omega
  omega

theorem pigeonhole_nat (n : Nat) (f : Nat → Nat)
    (hf : ∀ i ≤ n, f i < n) :
    ∃ i j, i < j ∧ j ≤ n ∧ f i = f j := by
  revert f
  induction n with
  | zero =>
    intro f hf
    have h0 := hf 0 (by omega)
    omega
  | succ n ih =>
    intro f hf
    by_cases hSome : ∃ i, i ≤ n + 1 ∧ f i = n
    · rcases hSome with ⟨i0, hi0, hfi0⟩
      by_cases hTwo : ∃ j, j ≤ n + 1 ∧ j ≠ i0 ∧ f j = n
      · rcases hTwo with ⟨j, hj, hjne, hfj⟩
        have hjlt : j < i0 ∨ i0 < j := by omega
        rcases hjlt with hlt | hgt
        · exact ⟨j, i0, hlt, hi0, hfj.trans hfi0.symm⟩
        · exact ⟨i0, j, hgt, hj, hfi0.trans hfj.symm⟩
      · let unskip : Nat → Nat := fun k => if k < i0 then k else k + 1
        let g : Nat → Nat := fun k => f (unskip k)
        have hg : ∀ k ≤ n, g k < n := by
          intro k hk
          change f (unskip k) < n
          have hku : unskip k ≤ n + 1 := by
            dsimp only [unskip]
            split <;> omega
          have hklt := hf (unskip k) hku
          have hne : f (unskip k) ≠ n := by
            intro he
            have hunne : unskip k ≠ i0 := by
              dsimp only [unskip]
              split <;> omega
            exact hTwo ⟨unskip k, hku, hunne, he⟩
          omega
        rcases ih g hg with ⟨k, l, hkl, hl, heq⟩
        refine ⟨unskip k, unskip l, ?_, ?_, heq⟩
        · dsimp only [unskip]
          split <;> split <;> omega
        · dsimp only [unskip]
          split <;> omega
    · have hrestrict : ∀ i ≤ n, f i < n := by
        intro i hi
        have hi' := hf i (by omega)
        have hne : f i ≠ n := by
          intro he
          exact hSome ⟨i, by omega, he⟩
        omega
      rcases ih f hrestrict with ⟨i, j, hij, hj, heq⟩
      exact ⟨i, j, hij, by omega, heq⟩

theorem exists_pow2_dvd_lt {B : Nat} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∃ d, 1 ≤ d ∧ d < B ∧ B ∣ (2 ^ d - 1) := by
  let n := B - 1
  let f : Nat → Nat := fun i => (2 ^ i % B) - 1
  have hBpos : 0 < B := by omega
  have hcop2 : Nat.Coprime B 2 := coprime_two_of_odd hodd
  have hrem_pos : ∀ i, 0 < 2 ^ i % B := by
    intro i
    apply Nat.pos_of_ne_zero
    intro hz
    have hdvd : B ∣ 2 ^ i := Nat.dvd_of_mod_eq_zero hz
    have hcone : Nat.Coprime B (2 ^ i) := hcop2.pow_right i
    have hB1 : B = 1 := hcone.eq_one_of_dvd hdvd
    omega
  have hf : ∀ i ≤ n, f i < n := by
    intro i _
    have hlt := Nat.mod_lt (2 ^ i) hBpos
    have hpos := hrem_pos i
    dsimp only [f, n]
    omega
  rcases pigeonhole_nat n f hf with ⟨i, j, hij, hj, hfeq⟩
  have hrem_i := hrem_pos i
  have hrem_j := hrem_pos j
  have hmod_eq : 2 ^ j % B = 2 ^ i % B := by
    dsimp only [f] at hfeq
    omega
  have hdvd_diff : B ∣ 2 ^ j - 2 ^ i := by
    rw [Nat.dvd_iff_mod_eq_zero]
    exact Nat.sub_mod_eq_zero_of_mod_eq hmod_eq
  let d := j - i
  have hj_eq : j = i + d := by dsimp only [d]; omega
  have hrewrite : 2 ^ j - 2 ^ i = 2 ^ i * (2 ^ d - 1) := by
    rw [hj_eq, Nat.pow_add, Nat.mul_sub_left_distrib]
    simp
  have hdvd_prod : B ∣ 2 ^ i * (2 ^ d - 1) := by
    rwa [← hrewrite]
  have hcancel : Nat.Coprime B (2 ^ i) := hcop2.pow_right i
  have hdvd : B ∣ 2 ^ d - 1 := hcancel.dvd_of_dvd_mul_left hdvd_prod
  refine ⟨d, ?_, ?_, hdvd⟩
  · dsimp only [d]
    omega
  · dsimp only [d, n] at hj ⊢
    omega

private theorem exists_minimal_order {B : Nat} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∃ d, 1 ≤ d ∧ d < B ∧ B ∣ (2 ^ d - 1) ∧
      ∀ r, 1 ≤ r → r < d → ¬ B ∣ (2 ^ r - 1) := by
  rcases exists_pow2_dvd_lt hB hodd with ⟨d0, hd0pos, hd0lt, hd0div⟩
  let P : Nat → Prop := fun d => B ∣ 2 ^ d - 1
  have hmin_le : ∀ m, (∃ d, 1 ≤ d ∧ d ≤ m ∧ P d) →
      ∃ d, 1 ≤ d ∧ d ≤ m ∧ P d ∧ ∀ r, 1 ≤ r → r < d → ¬ P r := by
    intro m
    induction m with
    | zero =>
      intro h
      rcases h with ⟨d, hdpos, hdle, _⟩
      omega
    | succ m ih =>
      intro h
      by_cases hPrev : ∃ d, 1 ≤ d ∧ d ≤ m ∧ P d
      · rcases ih hPrev with ⟨d, hdpos, hdle, hdP, hmin⟩
        exact ⟨d, hdpos, by omega, hdP, hmin⟩
      · rcases h with ⟨d, hdpos, hdle, hdP⟩
        have hnot_le : ¬ d ≤ m := by
          intro hdm
          exact hPrev ⟨d, hdpos, hdm, hdP⟩
        have hdEq : d = m + 1 := by omega
        have hPd : P (m + 1) := by
          rwa [hdEq] at hdP
        refine ⟨m + 1, by omega, by omega, hPd, ?_⟩
        intro r hrpos hrlt hPr
        exact hPrev ⟨r, hrpos, by omega, hPr⟩
  have hex : ∃ d, 1 ≤ d ∧ d ≤ d0 ∧ P d := ⟨d0, hd0pos, by omega, hd0div⟩
  rcases hmin_le d0 hex with ⟨d, hdpos, hdle, hdP, hmin⟩
  exact ⟨d, hdpos, by omega, hdP, hmin⟩

private theorem dvd_pow_sub_one_of_dvd {B a q : Nat} (hB : 1 < B) (ha1 : 1 ≤ a)
    (h : B ∣ a - 1) : B ∣ a ^ q - 1 := by
  have ha_mod : a % B = 1 := by
    rcases h with ⟨k, hk⟩
    have haeq : a = B * k + 1 := by omega
    rw [haeq, Nat.add_comm, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hB
  have hpowmod : a ^ q % B = 1 := by
    rw [Nat.pow_mod, ha_mod]
    simp [Nat.mod_eq_of_lt hB]
  have hdm := Nat.div_add_mod (a ^ q) B
  rw [hpowmod] at hdm
  refine ⟨a ^ q / B, ?_⟩
  omega

private theorem minimal_order_dvd {B p d : Nat} (hB : 1 < B) (hdpos : 1 ≤ d)
    (hmin : ∀ r, 1 ≤ r → r < d → ¬ B ∣ (2 ^ r - 1))
    (hddiv : B ∣ (2 ^ d - 1)) (hpdiv : B ∣ (2 ^ p - 1)) : d ∣ p := by
  rw [Nat.dvd_iff_mod_eq_zero]
  apply Classical.byContradiction
  intro hne
  let q := p / d
  let r := p % d
  have hdpos' : 0 < d := by omega
  have hdm : d * q + r = p := by
    dsimp only [q, r]
    exact Nat.div_add_mod p d
  have hrlt : r < d := by
    dsimp only [r]
    exact Nat.mod_lt p hdpos'
  have hrpos : 1 ≤ r := by
    dsimp only [r] at hne ⊢
    omega
  have hqdiv : B ∣ ((2 ^ d) ^ q - 1) :=
    dvd_pow_sub_one_of_dvd (B := B) (a := 2 ^ d) (q := q) hB
      (Nat.one_le_two_pow) hddiv
  have hqdiv' : B ∣ 2 ^ (d * q) - 1 := by
    rw [Nat.pow_mul]
    exact hqdiv
  let A := 2 ^ (d * q)
  have hAdiv : B ∣ A - 1 := hqdiv'
  have hfirst : B ∣ 2 ^ r * (A - 1) := by
    rcases hAdiv with ⟨c, hc⟩
    refine ⟨2 ^ r * c, ?_⟩
    rw [hc]
    grind
  have hp_eq : 2 ^ p = 2 ^ r * A := by
    dsimp only [A]
    rw [← hdm, Nat.pow_add]
    rw [Nat.mul_comm (2 ^ r) (2 ^ (d * q))]
  have hsplit : 2 ^ p - 1 = 2 ^ r * (A - 1) + (2 ^ r - 1) := by
    rw [hp_eq]
    have hr1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hA1 : 1 ≤ A := by
      dsimp only [A]
      exact Nat.one_le_two_pow
    have h1 : 2 ^ r * (A - 1) = 2 ^ r * A - 2 ^ r := by
      rw [Nat.mul_sub_left_distrib]
      simp
    have hge : 2 ^ r ≤ 2 ^ r * A := by
      simpa using Nat.mul_le_mul_left (2 ^ r) hA1
    rw [h1]
    omega
  have hdiff : B ∣ (2 ^ p - 1) - 2 ^ r * (A - 1) :=
    Nat.dvd_sub hpdiv hfirst
  have hdiffeq : (2 ^ p - 1) - 2 ^ r * (A - 1) = 2 ^ r - 1 := by
    omega
  have hrdiv : B ∣ 2 ^ r - 1 := by
    rwa [hdiffeq] at hdiff
  exact hmin r hrpos hrlt hrdiv

theorem ew_ne_zero_of_word {w : List Nat} {u x : Nat}
    (hbits : ∀ q ∈ w, q = 0 ∨ q = 1)
    (hlen : 1 ≤ w.length)
    (hx1 : 1 ≤ x) (hxu : x ≤ u) :
    ew w u x ≠ 0 := by
  intro hew
  have hp1 : 1 ≤ w.length := hlen
  have h_hpos : 0 < hval w.length := hval_pos hp1
  have h_hposI : (0 : Int) < (hval w.length : Int) := by exact_mod_cast h_hpos
  have hsq : (hval w.length : Int) ^ 2 =
      (hval w.length : Int) * (hval w.length : Int) := by
    rw [show (2 : Nat) = 1 + 1 by omega, Int.pow_add, Int.pow_one]
  have hh2pos : 0 < (hval w.length : Int) ^ 2 := by
    rw [hsq]
    have hm := Int.mul_pos h_hposI h_hposI
    exact hm
  have hh2ne : (hval w.length : Int) ^ 2 ≠ 0 := by
    rw [hsq]
    have hI : (hval w.length : Int) ≠ 0 := by exact_mod_cast Nat.ne_of_gt h_hpos
    exact Int.mul_ne_zero hI hI
  have hC_lt : Cw w < 2 ^ w.length := Cw_lt_pow w hbits
  by_cases hC0 : Cw w = 0
  · have hzero : ∀ q ∈ w, q = 0 := Cw_eq_zero w hbits hC0
    obtain ⟨hc, hd⟩ := Dw_all_zero w hzero
    have heq0 : ew w u x = (hval w.length : Int) ^ 2 * (x : Int) := by
      unfold ew
      dsimp only
      rw [hc, hd]
      grind
    have hposx : (0 : Int) < (x : Int) := by exact_mod_cast hx1
    have hposprod : 0 < (hval w.length : Int) ^ 2 * (x : Int) :=
      Int.mul_pos hh2pos hposx
    omega
  by_cases hCmax : Cw w = 2 ^ w.length - 1
  · have hall1 : ∀ q ∈ w, q = 1 :=
      Cw_eq_max w hbits (by simpa using hCmax)
    obtain ⟨hcOne, hDone⟩ := Dw_all_one w hall1
    have hCval : Cw w = hval w.length := by
      simpa [hval] using hCmax
    have hDone' : Dw w + w.length = 2 * hval w.length := by
      simpa [hval] using hDone
    have hCdI : (Cw w : Int) = (hval w.length : Int) := by
      exact_mod_cast hCval
    have hDdI : (Dw w : Int) + (w.length : Int) =
        2 * (hval w.length : Int) := by
      exact_mod_cast hDone'
    have heq1 : ew w u x =
        (hval w.length : Int) ^ 2 * ((x : Int) - (u : Int) - 2) := by
      unfold ew
      dsimp only
      grind
    have hprod0 : (hval w.length : Int) ^ 2 *
        ((x : Int) - (u : Int) - 2) = 0 := by
      rw [← heq1]
      exact hew
    have hfac0 : (x : Int) - (u : Int) - 2 = 0 := by
      rcases Int.mul_eq_zero.mp hprod0 with h | h
      · exact False.elim (hh2ne h)
      · exact h
    omega
  have hCpos : 0 < Cw w := by omega
  have hCltmax : Cw w < 2 ^ w.length - 1 := by omega
  have hCltH : Cw w < hval w.length := by
    simpa [hval] using hCltmax
  let g : Nat := Nat.gcd (Cw w) (hval w.length)
  rcases Nat.exists_coprime (Cw w) (hval w.length) with ⟨v, B, hcop, hCeq, hHeq⟩
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right (Cw w) h_hpos
  have hvne : v ≠ 0 := by
    intro hv
    rw [hv, Nat.zero_mul] at hCeq
    omega
  have hvpos : 0 < v := Nat.pos_of_ne_zero hvne
  have hBne : B ≠ 0 := by
    intro hb0
    rw [hb0, Nat.zero_mul] at hHeq
    omega
  have hBpos : 0 < B := Nat.pos_of_ne_zero hBne
  have hvltB : v < B := by
    have hlt : v * g < B * g := by
      rw [← hCeq, ← hHeq]
      simpa [g] using hCltH
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hBdivH : B ∣ hval w.length := ⟨g, hHeq⟩
  have hpdiv : B ∣ 2 ^ w.length - 1 := by
    simpa [hval] using hBdivH
  have hpow2ge2 : 2 ≤ 2 ^ w.length := by
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) hp1
    simpa using hm
  have hhvalodd : hval w.length % 2 = 1 := by
    unfold hval
    rw [Nat.two_pow_sub_one_mod_two]
    apply Nat.mod_eq_of_lt
    omega
  have hBodd : B % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one B with h0 | h1
    · exfalso
      have h2dB : 2 ∣ B := Nat.dvd_iff_mod_eq_zero.mpr h0
      have h2dH : 2 ∣ hval w.length := Nat.dvd_trans h2dB hBdivH
      have hmod0 : hval w.length % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2dH
      omega
    · exact h1
  have hBne1 : B ≠ 1 := by
    intro hB1
    rw [hB1] at hHeq
    simp only [Nat.one_mul] at hHeq
    have hvge1 : 1 ≤ v := by omega
    have hCh : hval w.length ≤ Cw w := by
      rw [hCeq, hHeq]
      have hm := Nat.mul_le_mul_right g hvge1
      simpa using hm
    omega
  have hBne2 : B ≠ 2 := by
    intro hB2
    rw [hB2] at hBodd
    exact (by decide : ¬ (2 % 2 = 1)) hBodd
  have hBge3 : 3 ≤ B := by omega
  rcases exists_minimal_order hBge3 hBodd with
    ⟨d, hdpos, hdlt, hddiv, hdmin⟩
  have hdvd_p : d ∣ w.length :=
    minimal_order_dvd (B := B) (p := w.length) (d := d)
      (by omega) hdpos hdmin hddiv hpdiv
  rcases hdvd_p with ⟨t, ht⟩
  have htd : t * d = w.length := by
    rw [Nat.mul_comm]
    exact ht.symm
  have hBdvdS : B ∣ hval d := by
    simpa [hval] using hddiv
  let k0 := hval d / B
  have hs_eq : hval d = B * k0 := by
    dsimp only [k0]
    exact (Nat.mul_div_cancel' hBdvdS).symm
  have hs_pos : 0 < hval d := hval_pos hdpos
  have hk0pos : 0 < k0 := by
    apply Nat.pos_of_ne_zero
    intro hk0
    rw [hk0, Nat.mul_zero] at hs_eq
    omega
  let Cstar := k0 * v
  let wstar := natToBits d Cstar
  have hCstar_lt : Cstar < 2 ^ d := by
    have h1 : k0 * v < k0 * B := (Nat.mul_lt_mul_left hk0pos).mpr hvltB
    have h2 : k0 * B = B * k0 := Nat.mul_comm _ _
    have hslt : hval d < 2 ^ d := by
      unfold hval
      have hp := Nat.two_pow_pos d
      omega
    calc Cstar = k0 * v := rfl
      _ < k0 * B := h1
      _ = B * k0 := h2
      _ = hval d := hs_eq.symm
      _ < 2 ^ d := hslt
  have hwstar_len : wstar.length = d := by
    dsimp only [wstar]
    exact natToBits_length d Cstar
  have hCstar_Cw : Cw wstar = Cstar := by
    dsimp only [wstar]
    exact Cw_natToBits d Cstar hCstar_lt
  have hsI : (hval d : Int) = (B : Int) * (k0 : Int) := by
    exact_mod_cast hs_eq
  have hhI : (hval w.length : Int) = (B : Int) * (g : Int) := by
    exact_mod_cast hHeq
  have hCstarI : (Cstar : Int) = (k0 : Int) * (v : Int) := by
    dsimp only [Cstar]
    rw [Int.natCast_mul]
  have hCw_rep : Cw (repeatWord wstar t) = Cw w := by
    have hcr := Cw_repeat wstar t
    have hcr1 : (hval d : Int) * (Cw (repeatWord wstar t) : Int) =
        (hval (t * d) : Int) * (Cw wstar : Int) := by
      simpa [hwstar_len] using hcr
    rw [htd, hCstar_Cw, hsI, hhI, hCstarI] at hcr1
    have hBk_ne : (B : Int) * (k0 : Int) ≠ 0 := by
      apply Int.mul_ne_zero
      · exact_mod_cast Nat.ne_of_gt hBpos
      · exact_mod_cast Nat.ne_of_gt hk0pos
    have hfac : ((B : Int) * (k0 : Int)) *
          (Cw (repeatWord wstar t) : Int) =
        ((B : Int) * (k0 : Int)) * ((g : Int) * (v : Int)) := by
      rw [hcr1]
      grind
    have hcancel := Int.eq_of_mul_eq_mul_left hBk_ne hfac
    have hCwI : (Cw w : Int) = (v : Int) * (g : Int) := by
      exact_mod_cast hCeq
    have hCwI2 : (Cw (repeatWord wstar t) : Int) = (Cw w : Int) := by
      rw [hcancel, hCwI]
      grind
    exact_mod_cast hCwI2
  have hrep_mem : ∀ q ∈ repeatWord wstar t, q = 0 ∨ q = 1 :=
    repeatWord_mem (natToBits_mem d Cstar) t
  have hweq : w = repeatWord wstar t := by
    apply Cw_inj
    · rw [repeatWord_length, hwstar_len, htd]
    · exact hbits
    · exact hrep_mem
    · exact hCw_rep.symm
  have hew_rep : ew (repeatWord wstar t) u x = 0 := by
    rw [← hweq]
    exact hew
  have hrew := ew_repeat wstar t u x
  rw [hwstar_len, htd, hew_rep, Int.mul_zero] at hrew
  have hew_star : ew wstar u x = 0 := by
    rcases Int.mul_eq_zero.mp hrew.symm with h | h
    · exact False.elim (hh2ne h)
    · exact h
  rcases RumorH1.Four.ew_zero_dvd wstar hew_star with ⟨K, hK⟩
  have hK' : (d : Int) * (Cstar : Int) = (hval d : Int) * K := by
    simpa [hwstar_len, hCstar_Cw] using hK
  rw [hCstarI, hsI] at hK'
  have hK1 : (k0 : Int) * ((d : Int) * (v : Int)) =
      (k0 : Int) * ((B : Int) * K) := by
    calc (k0 : Int) * ((d : Int) * (v : Int))
        = (d : Int) * ((k0 : Int) * (v : Int)) := by grind
      _ = (B : Int) * (k0 : Int) * K := hK'
      _ = (k0 : Int) * ((B : Int) * K) := by grind
  have hk0I_ne : (k0 : Int) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hk0pos
  have hK2 : (d : Int) * (v : Int) = (B : Int) * K :=
    Int.eq_of_mul_eq_mul_left hk0I_ne hK1
  have hdv_nonneg : (0 : Int) ≤ (d : Int) * (v : Int) :=
    Int.mul_nonneg (by exact_mod_cast Nat.zero_le d)
      (by exact_mod_cast Nat.zero_le v)
  have hBKnonneg : (0 : Int) ≤ (B : Int) * K := by
    rwa [← hK2]
  have hBposI : (0 : Int) < (B : Int) := by exact_mod_cast hBpos
  have hKnonneg : (0 : Int) ≤ K :=
    Int.nonneg_of_mul_nonneg_right hBKnonneg hBposI
  let KN := K.toNat
  have hKNcast : (KN : Int) = K := Int.toNat_of_nonneg hKnonneg
  have hKnat_cast : ((d * v : Nat) : Int) = ((B * KN : Nat) : Int) := by
    rw [Int.natCast_mul, Int.natCast_mul, hKNcast]
    exact hK2
  have hKnat : d * v = B * KN := by
    exact_mod_cast hKnat_cast
  have hBdv : B ∣ d * v := ⟨KN, hKnat⟩
  have hBdv' : B ∣ v * d := by
    rwa [Nat.mul_comm] at hBdv
  have hBd : B ∣ d := hcop.symm.dvd_of_dvd_mul_left hBdv'
  have hBleD : B ≤ d := Nat.le_of_dvd (by omega : 0 < d) hBd
  omega

theorem ew_ne_zero_of_bits {u x p : Nat}
    (hx1 : 1 ≤ x) (hxu : x ≤ u) (hp : 1 ≤ p) :
    ew (bits u x p) u x ≠ 0 := by
  apply ew_ne_zero_of_word (hbits := bits_mem hxu p)
  · simpa [bits_len hxu p] using hp
  · exact hx1
  · exact hxu

/-! ## Module C: main quantitative bounds -/

theorem second_diff_power_bound {u x p L : Nat}
    (hx1 : 1 ≤ x) (hxu : x ≤ u) (hp : 1 ≤ p) (hpL : p < L)
    (heq : bits u x L = bits (u + p) (run u x p) L) :
    2 ^ (L - p - 1) ≤ u + L - 1 := by
  have hple : p ≤ L := by omega
  have hpow := second_diff_pow (u := u) (x := x) (p := p) (L := L)
    (j := L - p) hxu (Nat.le_refl (L - p)) heq
  have hd0eq := delta0_eq_ew (u := u) (x := x) (p := p) (L := L)
    hxu hple heq
  have hd0ne : delta u x p 0 ≠ 0 := by
    rw [hd0eq]
    exact ew_ne_zero_of_bits hx1 hxu hp
  have hd0abs : 1 ≤ (delta u x p 0).natAbs := by
    have hpos : 0 < (delta u x p 0).natAbs := Int.natAbs_pos.mpr hd0ne
    omega
  have hDabs : (delta u x p (L - p)).natAbs =
      (2 ^ (L - p)) * (delta u x p 0).natAbs := by
    rw [hpow, Int.natAbs_mul, Int.natAbs_natCast]
  have hDbounds := second_diff_abs_upper (u := u) (x := x) (p := p) (L := L)
    hp hpL
  have hcastR : ((2 * (u + L - 1) : Nat) : Int) =
      2 * ((u + L : Nat) : Int) - 2 := by
    have huL : u + L = (u + L - 1) + 1 := by omega
    have hcast : ((u + L : Nat) : Int) = ((u + L - 1 : Nat) : Int) + 1 := by
      rw [huL, Int.natCast_add]
      rfl
    rw [Int.natCast_mul, hcast]
    grind
  have hDabs_le : (delta u x p (L - p)).natAbs ≤ 2 * (u + L - 1) := by
    rcases Int.natAbs_eq (delta u x p (L - p)) with hpos | hneg
    · rw [hpos] at hDbounds
      have hnI : ((delta u x p (L - p)).natAbs : Int) ≤
          ((2 * (u + L - 1) : Nat) : Int) := by
        rw [hcastR]
        exact hDbounds.2
      exact_mod_cast hnI
    · rw [hneg] at hDbounds
      have hnI : ((delta u x p (L - p)).natAbs : Int) ≤
          ((2 * (u + L - 1) : Nat) : Int) := by
        rw [hcastR]
        omega
      exact_mod_cast hnI
  have hle : 2 ^ (L - p) ≤ 2 * (u + L - 1) := by
    calc 2 ^ (L - p) = 2 ^ (L - p) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (L - p) * (delta u x p 0).natAbs :=
        Nat.mul_le_mul_left _ hd0abs
      _ = (delta u x p (L - p)).natAbs := hDabs.symm
      _ ≤ 2 * (u + L - 1) := hDabs_le
  have hsplit : 2 ^ (L - p) = 2 * 2 ^ (L - p - 1) := by
    have hLp_eq : L - p = (L - p - 1) + 1 := by omega
    calc 2 ^ (L - p) = 2 ^ ((L - p - 1) + 1) :=
          congrArg (fun n : Nat => 2 ^ n) hLp_eq
      _ = 2 ^ (L - p - 1) * 2 := Nat.pow_succ _ _
      _ = 2 * 2 ^ (L - p - 1) := Nat.mul_comm _ _
  omega

theorem universal_lag_bound {u x p L h1 : Nat}
    (hx1 : 1 ≤ x) (hxu : x ≤ u) (hp : 1 ≤ p)
    (heq : bits u x L = bits (u + p) (run u x p) L)
    (hh1 : 1 ≤ h1) (hb1 : u + L ≤ 2 ^ h1) :
    L ≤ p + h1 := by
  by_cases hLp : L ≤ p
  · omega
  · have hpL : p < L := by omega
    apply Classical.byContradiction
    intro hnot
    have hlt : p + h1 < L := by omega
    have hhle : h1 ≤ L - p - 1 := by omega
    have hpowle : 2 ^ h1 ≤ 2 ^ (L - p - 1) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hhle
    have hpowbound := second_diff_power_bound hx1 hxu hp hpL heq
    have hpos : 0 < 2 ^ h1 := Nat.pow_pos (by decide : 0 < 2)
    omega

end RumorH1.SecondDiff
