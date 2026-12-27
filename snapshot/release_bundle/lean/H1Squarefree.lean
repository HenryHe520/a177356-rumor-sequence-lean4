import H1SecondDiff

/-!
# Squarefree denominators and the finite non-vanishing obstruction

This module formalizes Lemma 2.1 and Corollary 2.2 of the v2 report using
only the Lean standard library and the affine-word calculus in
`H1SecondDiff`.
-/
namespace RumorH1.Squarefree
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff

/-! ## Elementary prime and divisibility facts -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def SquarefreeNat (Q : Nat) : Prop :=
  1 ≤ Q ∧ ∀ p, IsPrime p → ¬ (p * p ∣ Q)

theorem isPrime_two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem isPrime_one_lt {p : Nat} (hp : IsPrime p) : 1 < p := by
  have := hp.1
  omega

theorem isPrime_pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1
  omega

theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p)
    (hpa : ¬ p ∣ a) : Nat.Coprime p a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hgd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
  rcases hp.2 (Nat.gcd p a) hgd with h1 | hp_eq
  · exact h1
  · exfalso
    apply hpa
    rw [← hp_eq]
    exact Nat.gcd_dvd_right p a

theorem isPrime_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases hpa : p ∣ a
  · exact Or.inl hpa
  · exact Or.inr ((isPrime_coprime_of_not_dvd hp hpa).dvd_of_dvd_mul_left h)

theorem isPrime_dvd_pow {p a k : Nat} (hp : IsPrime p)
    (h : p ∣ a ^ k) : p ∣ a := by
  induction k with
  | zero =>
    simp at h
    have hp1 : p ≠ 1 := by have := hp.1; omega
    exact False.elim (hp1 h)
  | succ k ih =>
    rw [Nat.pow_succ] at h
    rcases isPrime_dvd_mul hp h with h' | h'
    · exact ih h'
    · exact h'

theorem isPrime_not_dvd_one {p : Nat} (hp : IsPrime p) : ¬ p ∣ 1 := by
  intro h
  have hp1 : p = 1 := Nat.eq_one_of_dvd_one h
  have := hp.1
  omega

theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpn : IsPrime n
    · exact ⟨n, hpn, Nat.dvd_refl n⟩
    · have hnot : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hnone
        apply hpn
        refine ⟨hn, ?_⟩
        intro d hd
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hdn : d = n
          · exact Or.inr hdn
          · exact False.elim (hnone ⟨d, hd, hd1, hdn⟩)
      rcases hnot with ⟨d, hdn, hd1, hdne⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
      have hdlt : d < n := by omega
      have hdge : 2 ≤ d := by omega
      rcases ih d hdlt hdge with ⟨p, hp, hpd⟩
      exact ⟨p, hp, Nat.dvd_trans hpd hdn⟩

theorem odd_of_dvd_odd {d m : Nat} (hm : m % 2 = 1) (hd : d ∣ m) :
    d % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · exfalso
    have h2d : 2 ∣ d := Nat.dvd_iff_mod_eq_zero.mpr h0
    have h2m : 2 ∣ m := Nat.dvd_trans h2d hd
    have hm0 : m % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2m
    omega
  · exact h1

theorem isPrime_ge_three_of_odd {p : Nat} (hp : IsPrime p)
    (hodd : p % 2 = 1) : 3 ≤ p := by
  have := hp.1
  omega

/-! ## The multiplicative order of two -/

def IsOrder (B d : Nat) : Prop :=
  1 ≤ d ∧ B ∣ 2 ^ d - 1 ∧
    ∀ r, 1 ≤ r → r < d → ¬ B ∣ 2 ^ r - 1

theorem exists_order_of_odd {B : Nat} (hB : 3 ≤ B) (hodd : B % 2 = 1) :
    ∃ d, IsOrder B d := by
  rcases exists_pow2_dvd_lt hB hodd with ⟨d0, hd0pos, _, hd0div⟩
  let P : Nat → Prop := fun d => B ∣ 2 ^ d - 1
  have hmin_le : ∀ m, (∃ d, 1 ≤ d ∧ d ≤ m ∧ P d) →
      ∃ d, 1 ≤ d ∧ d ≤ m ∧ P d ∧
        ∀ r, 1 ≤ r → r < d → ¬ P r := by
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
  rcases hmin_le d0 ⟨d0, hd0pos, Nat.le_refl d0, hd0div⟩ with
    ⟨d, hdpos, _, hdP, hmin⟩
  exact ⟨d, hdpos, hdP, hmin⟩

private theorem dvd_pow_sub_one_of_dvd {B a q : Nat} (hB : 1 < B)
    (ha1 : 1 ≤ a) (h : B ∣ a - 1) : B ∣ a ^ q - 1 := by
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

theorem order_dvd_of_dvd {B d p : Nat} (hB : 1 < B)
    (hord : IsOrder B d) (hpdiv : B ∣ 2 ^ p - 1) : d ∣ p := by
  rw [Nat.dvd_iff_mod_eq_zero]
  apply Classical.byContradiction
  intro hne
  let q := p / d
  let r := p % d
  have hdpos : 1 ≤ d := hord.1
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
      (Nat.one_le_two_pow) hord.2.1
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
  exact hord.2.2 r hrpos hrlt hrdiv

/-! ## Lifting a prime-power period -/

private def geom (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geom a n * a + 1

private theorem geom_succ (a n : Nat) :
    geom a (n + 1) = geom a n * a + 1 := rfl

private theorem geom_mul_sub (a n : Nat) (ha : 1 ≤ a) :
    (a - 1) * geom a n = a ^ n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ih, Nat.pow_succ]
    have hpow : 1 ≤ a ^ n := Nat.pos_of_ne_zero (by
      have hpos : 0 < a := by omega
      exact Nat.ne_of_gt (Nat.pow_pos hpos))
    have hdist : (a ^ n - 1) * a = a ^ n * a - a := by
      rw [Nat.mul_sub_right_distrib]
      simp
    rw [hdist]
    have hge : a ≤ a ^ n * a := by
      calc a = a * 1 := by simp
        _ ≤ a * a ^ n := Nat.mul_le_mul_left a hpow
        _ = a ^ n * a := Nat.mul_comm a (a ^ n)
    omega

private theorem geom_mod_one {a p : Nat} (hp : 1 < p) (ha : a % p = 1) :
    ∀ n, geom a n % p = n % p := by
  intro n
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ, Nat.add_mod, Nat.mul_mod, ih, ha, Nat.mul_one]
    rw [Nat.mod_mod, Nat.mod_eq_of_lt hp]
    rw [Nat.add_mod n 1 p, Nat.mod_eq_of_lt hp]

private theorem mod_eq_one_of_dvd_pred {a p : Nat} (ha : 1 ≤ a) (hp : 1 < p)
    (h : p ∣ a - 1) : a % p = 1 := by
  rcases h with ⟨k, hk⟩
  have haeq : a = p * k + 1 := by omega
  rw [haeq, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt hp

theorem prime_dvd_geom {p a : Nat} (hp : 1 < p) (ha : a % p = 1) :
    p ∣ geom a p := by
  apply Nat.dvd_of_mod_eq_zero
  rw [geom_mod_one hp ha p, Nat.mod_self]

theorem prime_power_lift {p r : Nat} (hp : IsPrime p) (_hr : 1 ≤ r)
    (hdiv : p ∣ 2 ^ r - 1) :
    ∀ f : Nat, p ^ (f + 1) ∣ 2 ^ (r * p ^ f) - 1 := by
  intro f
  induction f with
  | zero =>
    simpa using hdiv
  | succ f ih =>
    let a := 2 ^ (r * p ^ f)
    have ha1 : 1 ≤ a := Nat.one_le_two_pow
    have hpdiv_a : p ∣ a - 1 := by
      have hp_dvd_pow : p ∣ p ^ (f + 1) := by
        rw [Nat.pow_succ]
        exact Nat.dvd_mul_left p (p ^ f)
      exact Nat.dvd_trans hp_dvd_pow ih
    have hmod : a % p = 1 :=
      mod_eq_one_of_dvd_pred ha1 (isPrime_one_lt hp) hpdiv_a
    have hgeom : p ∣ geom a p := prime_dvd_geom (isPrime_one_lt hp) hmod
    have hmul : p ^ (f + 1) * p ∣ (a - 1) * geom a p :=
      Nat.mul_dvd_mul ih hgeom
    have hfac : (a - 1) * geom a p = 2 ^ (r * p ^ (f + 1)) - 1 := by
      rw [geom_mul_sub a p ha1]
      dsimp only [a]
      rw [← Nat.pow_mul]
      congr 2
      rw [Nat.pow_succ]
      grind
    rw [← hfac]
    rw [show (f + 1) + 1 = (f + 1) + 1 from rfl, Nat.pow_succ]
    exact hmul

/-! ## Exact prime-power exponent of a divisor -/

private def primeExp (p : Nat) (m : Nat) : Nat :=
  if h : 2 ≤ p ∧ 0 < m ∧ p ∣ m then primeExp p (m / p) + 1 else 0
termination_by m
decreasing_by
  exact Nat.div_lt_self h.2.1 (by omega)

private theorem cancel_mul_dvd {p a b : Nat} (hp : 0 < p)
    (h : p * a ∣ p * b) : a ∣ b := by
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [hk, Nat.mul_assoc]

private theorem primeExp_spec (p : Nat) :
    ∀ m : Nat, 0 < m → 2 ≤ p →
      p ^ (primeExp p m) ∣ m ∧ ¬ p ^ (primeExp p m + 1) ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm hp
    by_cases hdiv : p ∣ m
    · have hmposdiv : 0 < m / p := Nat.div_pos (Nat.le_of_dvd hm hdiv) (by omega)
      have hlt : m / p < m := Nat.div_lt_self hm (by omega)
      have hspec := ih (m / p) hlt hmposdiv hp
      have heq : primeExp p m = primeExp p (m / p) + 1 := by
        rw [primeExp]
        rw [dif_pos ⟨hp, hm, hdiv⟩]
      obtain ⟨hdvd, hnot⟩ := hspec
      constructor
      · rw [heq, Nat.pow_succ]
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨k, ?_⟩
        calc m = p * (m / p) := (Nat.mul_div_cancel' hdiv).symm
          _ = p * (p ^ primeExp p (m / p) * k) := congrArg (fun x => p * x) hk
          _ = p ^ primeExp p (m / p) * p * k := by grind
      · rw [heq]
        intro hbad
        have hbad_eq : p ^ (primeExp p (m / p) + 1 + 1) =
            p * p ^ (primeExp p (m / p) + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hbad_eq] at hbad
        have hbad' : p * p ^ (primeExp p (m / p) + 1) ∣ p * (m / p) := by
          rw [Nat.mul_div_cancel' hdiv]
          exact hbad
        exact hnot (cancel_mul_dvd (by omega) hbad')
    · have heq : primeExp p m = 0 := by
        rw [primeExp]
        rw [dif_neg (by omega)]
      rw [heq]
      refine ⟨?_, ?_⟩
      · exact Nat.one_dvd m
      · simpa using hdiv

private theorem exists_exponent_lt_prime {ell : Nat} (hell : IsPrime ell) :
    ∀ m : Nat, 1 ≤ m → m % 2 = 1 →
      (∀ p, IsPrime p → p ∣ m → p < ell) →
      ∃ M : Nat, ¬ ell ∣ M ∧ m ∣ 2 ^ M - 1 := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm1 hm_odd hbound
    by_cases hmOne : m = 1
    · subst m
      refine ⟨1, ?_, ?_⟩
      · simpa using isPrime_not_dvd_one hell
      · simp
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨p, hp, hpm⟩ := exists_prime_dvd hm2
      have hp_odd : p % 2 = 1 := odd_of_dvd_odd hm_odd hpm
      have hp_lt_ell : p < ell := hbound p hp hpm
      let f := primeExp p m
      have hspec := primeExp_spec p m (by omega) hp.1
      have hf_pos : 1 ≤ f := by
        apply Nat.pos_of_ne_zero
        intro hf0
        have hpdiv : p ^ (f + 1) ∣ m := by
          rw [hf0]
          simpa using hpm
        exact hspec.2 hpdiv
      obtain ⟨m1, hm_eq⟩ := hspec.1
      have hp_not_m1 : ¬ p ∣ m1 := by
        intro hpm1
        rcases hpm1 with ⟨k, hk⟩
        have hpSucc : p ^ (f + 1) ∣ m := by
          refine ⟨k, ?_⟩
          rw [hm_eq, hk, Nat.pow_succ]
          grind
        exact hspec.2 hpSucc
      have hm1_pos : 0 < m1 := by
        apply Nat.pos_of_ne_zero
        intro h0
        rw [h0, Nat.mul_zero] at hm_eq
        omega
      have hm1_dvd_m : m1 ∣ m :=
        ⟨p ^ f, by rw [hm_eq, Nat.mul_comm]⟩
      have hm1_odd : m1 % 2 = 1 := odd_of_dvd_odd hm_odd hm1_dvd_m
      have hpf_ge2 : 2 ≤ p ^ f := by
        have hle : p ^ 1 ≤ p ^ f :=
          Nat.pow_le_pow_right (by omega : 0 < p) hf_pos
        have hple : p ≤ p ^ f := by simpa using hle
        have hp2 := hp.1
        exact Nat.le_trans hp2 hple
      have hm1_lt : m1 < m := by
        have hmul_ge : 2 * m1 ≤ p ^ f * m1 :=
          Nat.mul_le_mul_right m1 hpf_ge2
        exact Nat.lt_of_lt_of_le (by omega : m1 < 2 * m1) (by
          rw [hm_eq]
          exact hmul_ge)
      have hbound1 : ∀ q, IsPrime q → q ∣ m1 → q < ell := by
        intro q hq hqm1
        apply hbound q hq
        rcases hqm1 with ⟨k, hk⟩
        refine ⟨p ^ f * k, ?_⟩
        rw [hm_eq, hk]
        grind
      obtain ⟨M1, hnot_ell_M1, hm1_dvd⟩ :=
        ih m1 hm1_lt (by omega) hm1_odd hbound1
      have hp_ge3 : 3 ≤ p := isPrime_ge_three_of_odd hp hp_odd
      obtain ⟨r, hr1, hrlt, hrdiv⟩ :=
        exists_pow2_dvd_lt (B := p) hp_ge3 hp_odd
      have hr_lt_ell : r < ell := Nat.lt_trans hrlt hp_lt_ell
      have hnot_ell_r : ¬ ell ∣ r := by
        intro h
        have hle := Nat.le_of_dvd (by omega : 0 < r) h
        omega
      have hnot_ell_p : ¬ ell ∣ p := by
        intro h
        have hle := Nat.le_of_dvd (isPrime_pos hp) h
        omega
      have hnot_ell_ppow : ¬ ell ∣ p ^ (f - 1) := by
        intro h
        exact hnot_ell_p (isPrime_dvd_pow hell h)
      let Mp := r * p ^ (f - 1)
      have hnot_ell_Mp : ¬ ell ∣ Mp := by
        intro h
        rcases isPrime_dvd_mul hell h with h' | h'
        · exact hnot_ell_r h'
        · exact hnot_ell_ppow h'
      have hlift : p ^ f ∣ 2 ^ Mp - 1 := by
        have hf_eq : (f - 1) + 1 = f := by omega
        have h := prime_power_lift hp hr1 hrdiv (f - 1)
        dsimp only [Mp]
        rw [← hf_eq]
        exact h
      let M := Mp * M1
      refine ⟨M, ?_, ?_⟩
      · intro h
        rcases isPrime_dvd_mul hell h with h' | h'
        · exact hnot_ell_Mp h'
        · exact hnot_ell_M1 h'
      · have hpf_gt1 : 1 < p ^ f := by omega
        have hpf_dvd : p ^ f ∣ 2 ^ (Mp * M1) - 1 := by
          have h := dvd_pow_sub_one_of_dvd (B := p ^ f) (a := 2 ^ Mp)
            (q := M1) hpf_gt1 Nat.one_le_two_pow hlift
          rw [← Nat.pow_mul] at h
          exact h
        have hm1M : m1 ∣ 2 ^ (Mp * M1) - 1 := by
          by_cases hm1one : m1 = 1
          · rw [hm1one]
            exact Nat.one_dvd _
          · have hm1gt1 : 1 < m1 := by omega
            have h := dvd_pow_sub_one_of_dvd (B := m1) (a := 2 ^ M1)
              (q := Mp) hm1gt1 Nat.one_le_two_pow hm1_dvd
            rw [← Nat.pow_mul] at h
            rw [Nat.mul_comm M1 Mp] at h
            exact h
        have hcop : Nat.Coprime (p ^ f) m1 :=
          (isPrime_coprime_of_not_dvd hp hp_not_m1).pow_left f
        have hprod := hcop.mul_dvd_of_dvd_of_dvd hpf_dvd hm1M
        dsimp only [M]
        rwa [hm_eq]

private theorem exists_largest_prime_dvd {n : Nat} (hn : 2 ≤ n) :
    ∃ ell, IsPrime ell ∧ ell ∣ n ∧
      ∀ p, IsPrime p → p ∣ n → p ≤ ell := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hpn : IsPrime n
    · refine ⟨n, hpn, Nat.dvd_refl n, ?_⟩
      intro p hp hpndiv
      rcases hpn.2 p hpndiv with hp1 | hpeq
      · have := hp.1
        omega
      · exact Nat.le_of_eq hpeq
    · have hnot : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        apply Classical.byContradiction
        intro hnone
        apply hpn
        refine ⟨hn, ?_⟩
        intro d hd
        by_cases hd1 : d = 1
        · exact Or.inl hd1
        · by_cases hdn : d = n
          · exact Or.inr hdn
          · exact False.elim (hnone ⟨d, hd, hd1, hdn⟩)
      rcases hnot with ⟨d, hdn, hd1, hdne⟩
      have hnpos : 0 < n := by omega
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hnpos
      have hdle : d ≤ n := Nat.le_of_dvd hnpos hdn
      have hdlt : d < n := by omega
      have hdge : 2 ≤ d := by omega
      rcases hdn with ⟨k, hdk⟩
      have hdk' : d * k = n := hdk.symm
      have hd_dvd_n : d ∣ n := ⟨k, hdk⟩
      have hk2 : 2 ≤ k := by
        apply Classical.byContradiction
        intro hknot
        have hkl2 : k < 2 := Nat.lt_of_not_ge hknot
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with hk0 | hk1
        · rw [hk0, Nat.mul_zero] at hdk'
          omega
        · rw [hk1, Nat.mul_one] at hdk'
          omega
      have hkpos : 0 < k := by omega
      have hklt : k < n := by
        have hgt : k < 2 * k := by omega
        have hle : 2 * k ≤ d * k := Nat.mul_le_mul_right k hdge
        exact Nat.lt_of_lt_of_le hgt (by rwa [hdk'] at hle)
      obtain ⟨l1, hl1p, hl1d, hl1max⟩ := ih d hdlt hdge
      obtain ⟨l2, hl2p, hl2d, hl2max⟩ := ih k hklt hk2
      let ell := max l1 l2
      have hk_dvd_n : k ∣ n := ⟨d, by rw [← hdk', Nat.mul_comm]⟩
      have hellp : IsPrime ell := by
        rcases Nat.le_total l1 l2 with hle | hle
        · have heq : ell = l2 := Nat.max_eq_right hle
          rwa [heq]
        · have heq : ell = l1 := Nat.max_eq_left hle
          rwa [heq]
      have helld : ell ∣ n := by
        rcases Nat.le_total l1 l2 with hle | hle
        · have heq : ell = l2 := Nat.max_eq_right hle
          rw [heq]
          exact Nat.dvd_trans hl2d hk_dvd_n
        · have heq : ell = l1 := Nat.max_eq_left hle
          rw [heq]
          exact Nat.dvd_trans hl1d hd_dvd_n
      refine ⟨ell, hellp, helld, ?_⟩
      intro p hp hpn'
      rw [← hdk'] at hpn'
      rcases isPrime_dvd_mul hp hpn' with hpd | hpk
      · exact Nat.le_trans (hl1max p hp hpd) (Nat.le_max_left l1 l2)
      · exact Nat.le_trans (hl2max p hp hpk) (Nat.le_max_right l1 l2)

theorem exists_largest_prime_power {B : Nat} (hB : 3 ≤ B) :
    ∃ ell e, IsPrime ell ∧ 1 ≤ e ∧ ell ^ e ∣ B ∧ ¬ ell ^ (e + 1) ∣ B ∧
      ∀ p, IsPrime p → p ∣ B → p ≤ ell := by
  obtain ⟨ell, hellp, helld, hellmax⟩ := exists_largest_prime_dvd (by omega : 2 ≤ B)
  let e := primeExp ell B
  have hspec := primeExp_spec ell B (by omega) hellp.1
  have he1 : 1 ≤ e := by
    apply Nat.pos_of_ne_zero
    intro he0
    have hpow : ell ^ (e + 1) ∣ B := by
      rw [he0]
      simpa using helld
    exact hspec.2 hpow
  exact ⟨ell, e, hellp, he1, hspec.1, hspec.2, hellmax⟩

theorem not_pow_dvd_of_order {B ell e d : Nat}
    (hB3 : 3 ≤ B) (hBodd : B % 2 = 1)
    (hell : IsPrime ell) (he : 1 ≤ e)
    (hpow : ell ^ e ∣ B) (hnotpow : ¬ ell ^ (e + 1) ∣ B)
    (hmax : ∀ p, IsPrime p → p ∣ B → p ≤ ell)
    (hord : IsOrder B d) : ¬ ell ^ e ∣ d := by
  have hell_dvd_B : ell ∣ B := by
    have hell_dvd_pow : ell ∣ ell ^ e := by
      have hsplit : ell ^ e = ell ^ (e - 1) * ell := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [hsplit]
      exact Nat.dvd_mul_left ell (ell ^ (e - 1))
    exact Nat.dvd_trans hell_dvd_pow hpow
  rcases hpow with ⟨B', hB'⟩
  have hB'pos : 1 ≤ B' := by
    cases B' with
    | zero => rw [Nat.mul_zero] at hB'; omega
    | succ B' => omega
  have hB'odd : B' % 2 = 1 := by
    apply odd_of_dvd_odd hBodd
    exact ⟨ell ^ e, by rw [hB', Nat.mul_comm]⟩
  have hell_not_dvd_B' : ¬ ell ∣ B' := by
    intro hdvd
    rcases hdvd with ⟨c, hc⟩
    apply hnotpow
    refine ⟨c, ?_⟩
    rw [hB', hc, ← Nat.mul_assoc, ← Nat.pow_succ]
  have hcop_ell_B' : Nat.Coprime ell B' :=
    isPrime_coprime_of_not_dvd hell hell_not_dvd_B'
  have hcop : Nat.Coprime (ell ^ e) B' := hcop_ell_B'.pow_left e
  have hboundB' : ∀ p, IsPrime p → p ∣ B' → p < ell := by
    intro p hp hpB'
    have hpB : p ∣ B := by
      rcases hpB' with ⟨k, hk⟩
      refine ⟨ell ^ e * k, ?_⟩
      rw [hB', hk]
      grind
    have hle := hmax p hp hpB
    have hpne : p ≠ ell := by
      intro hpeq
      subst p
      exact hell_not_dvd_B' hpB'
    omega
  obtain ⟨M, hnot_ell_M, hB'dvd⟩ :=
    exists_exponent_lt_prime hell B' hB'pos hB'odd hboundB'
  have hell_odd : ell % 2 = 1 := odd_of_dvd_odd hBodd hell_dvd_B
  have hell_ge3 : 3 ≤ ell := isPrime_ge_three_of_odd hell hell_odd
  obtain ⟨r, hr1, hrlt, hrdiv⟩ :=
    exists_pow2_dvd_lt (B := ell) hell_ge3 hell_odd
  have hnot_ell_r : ¬ ell ∣ r := by
    intro h
    have hle := Nat.le_of_dvd (by omega : 0 < r) h
    omega
  have hlift0 := prime_power_lift hell hr1 hrdiv (e - 1)
  have hlift : ell ^ e ∣ 2 ^ (r * ell ^ (e - 1)) - 1 := by
    have heq : (e - 1) + 1 = e := by omega
    rwa [heq] at hlift0
  let N := r * ell ^ (e - 1) * M
  have hA_gt1 : 1 < ell ^ e := by
    have hbase : ell ^ 1 ≤ ell ^ e :=
      Nat.pow_le_pow_right (isPrime_pos hell) he
    have hbase' : ell ≤ ell ^ e := by simpa using hbase
    have hle : 3 ≤ ell ^ e := by
      exact Nat.le_trans hell_ge3 hbase'
    omega
  have hA_dvd : ell ^ e ∣ 2 ^ N - 1 := by
    have h := dvd_pow_sub_one_of_dvd (B := ell ^ e)
      (a := 2 ^ (r * ell ^ (e - 1))) (q := M) hA_gt1 Nat.one_le_two_pow hlift
    dsimp only [N]
    rwa [← Nat.pow_mul] at h
  have hB'_dvd : B' ∣ 2 ^ N - 1 := by
    by_cases hB'one : B' = 1
    · rw [hB'one]
      exact Nat.one_dvd _
    · have hB'gt1 : 1 < B' := by omega
      have h := dvd_pow_sub_one_of_dvd (B := B') (a := 2 ^ M)
        (q := r * ell ^ (e - 1)) hB'gt1 Nat.one_le_two_pow hB'dvd
      rw [← Nat.pow_mul] at h
      have hcomm : M * (r * ell ^ (e - 1)) = N := by
        dsimp only [N]
        grind
      rwa [hcomm] at h
  have hB_dvd : B ∣ 2 ^ N - 1 := by
    have hprod := hcop.mul_dvd_of_dvd_of_dvd hA_dvd hB'_dvd
    rwa [← hB'] at hprod
  have hdvdN : d ∣ N := order_dvd_of_dvd (by omega : 1 < B) hord hB_dvd
  intro hellpow_dvd_d
  have hellpow_dvd_N : ell ^ e ∣ N := Nat.dvd_trans hellpow_dvd_d hdvdN
  let a := ell ^ (e - 1)
  have ha_pos : 0 < a := Nat.pow_pos (isPrime_pos hell)
  have hNrewrite : N = a * (r * M) := by
    dsimp only [N, a]
    grind
  have hpowEq : ell ^ e = a * ell := by
    dsimp only [a]
    rw [← Nat.pow_succ]
    congr 1
    omega
  have hdiv : a * ell ∣ a * (r * M) := by
    rwa [hpowEq, hNrewrite] at hellpow_dvd_N
  have hell_dvd_rM : ell ∣ r * M := cancel_mul_dvd ha_pos hdiv
  rcases isPrime_dvd_mul hell hell_dvd_rM with hr | hM
  · exact hnot_ell_r hr
  · exact hnot_ell_M hM

private theorem pow_dvd_of_squarefree_mul {p e Q N : Nat} (hp : IsPrime p)
    (he : 1 ≤ e) (hQsq : ¬ p * p ∣ Q) (hdiv : p ^ (e + e) ∣ Q * N) :
    p ^ e ∣ N := by
  by_cases hpQ : p ∣ Q
  · rcases hpQ with ⟨q, hQq⟩
    have hpqnot : ¬ p ∣ q := by
      intro hpq
      apply hQsq
      rcases hpq with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [hQq, hr]
      grind
    have hcop_pq : Nat.Coprime p q := isPrime_coprime_of_not_dvd hp hpqnot
    have hE : p ^ (e + e) = p * p ^ (e + e - 1) := by
      have hk : e + e = (e + e - 1) + 1 := by omega
      calc p ^ (e + e) = p ^ ((e + e - 1) + 1) := congrArg (fun k => p ^ k) hk
        _ = p ^ (e + e - 1) * p := by rw [Nat.pow_succ]
        _ = p * p ^ (e + e - 1) := by rw [Nat.mul_comm]
    have htmp : p * p ^ (e + e - 1) ∣ p * (q * N) := by
      rw [← hE]
      rw [hQq] at hdiv
      simpa only [Nat.mul_assoc] using hdiv
    have hdiv' : p ^ (e + e - 1) ∣ q * N :=
      cancel_mul_dvd (isPrime_pos hp) htmp
    have hcopPow : Nat.Coprime (p ^ (e + e - 1)) q :=
      hcop_pq.pow_left (e + e - 1)
    have hN : p ^ (e + e - 1) ∣ N := hcopPow.dvd_of_dvd_mul_left hdiv'
    exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : e ≤ e + e - 1)) hN
  · have hcop : Nat.Coprime (p ^ (e + e)) Q :=
      (isPrime_coprime_of_not_dvd hp hpQ).pow_left (e + e)
    have hN : p ^ (e + e) ∣ N := hcop.dvd_of_dvd_mul_left hdiv
    exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega : e ≤ e + e)) hN

/-- Lemma 2.1 in divisibility form: a squarefree denominator cannot support
the periodic reference value `F_T(w^omega)`. -/
theorem periodic_denom_dvd {B d v T Q W ell e : Nat} {w : List Nat}
    (hB3 : 3 ≤ B) (hBodd : B % 2 = 1)
    (hell : IsPrime ell) (he : 1 ≤ e)
    (hpow : ell ^ e ∣ B) (hnotpow : ¬ ell ^ (e + 1) ∣ B)
    (hmax : ∀ p, IsPrime p → p ∣ B → p ≤ ell)
    (hdord : IsOrder B d) (_hw_len : w.length = d)
    (hvB : Nat.Coprime v B)
    (_hC : B * Cw w = hval d * v)
    (hQ : SquarefreeNat Q)
    (heq : B * hval d * W = Q * (B * (T * Cw w + Dw w) + d * v)) :
    False := by
  have hnotd : ¬ ell ^ e ∣ d :=
    not_pow_dvd_of_order hB3 hBodd hell he hpow hnotpow hmax hdord
  have hcop_ellv : Nat.Coprime (ell ^ e) v :=
    (hvB.coprime_dvd_right hpow).symm
  have hdv_not : ¬ ell ^ e ∣ d * v := by
    intro hdv
    exact hnotd (hcop_ellv.dvd_of_dvd_mul_right hdv)
  let Nsum := B * (T * Cw w + Dw w) + d * v
  have hfirst_div : ell ^ e ∣ B * (T * Cw w + Dw w) := by
    rcases hpow with ⟨k, hk⟩
    refine ⟨k * (T * Cw w + Dw w), ?_⟩
    rw [hk]
    grind
  have hN_not : ¬ ell ^ e ∣ Nsum := by
    intro hsum
    have hdiff : ell ^ e ∣ Nsum - B * (T * Cw w + Dw w) :=
      Nat.dvd_sub hsum hfirst_div
    have hdiff_eq : Nsum - B * (T * Cw w + Dw w) = d * v := by
      dsimp only [Nsum]
      rw [Nat.add_sub_cancel_left]
    rw [hdiff_eq] at hdiff
    exact hdv_not hdiff
  have hsdiv : ell ^ e ∣ hval d := by
    have hBdivS : B ∣ hval d := by
      simpa [hval] using hdord.2.1
    exact Nat.dvd_trans hpow hBdivS
  have hleft_div : ell ^ (e + e) ∣ B * hval d := by
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul hpow hsdiv
  have hleftW : ell ^ (e + e) ∣ B * hval d * W := by
    rcases hleft_div with ⟨k, hk⟩
    refine ⟨k * W, ?_⟩
    rw [hk]
    grind
  have hQN : ell ^ (e + e) ∣ Q * Nsum := by
    rw [← heq]
    exact hleftW
  have hQsq : ¬ ell * ell ∣ Q := hQ.2 ell hell
  have hNdiv : ell ^ e ∣ Nsum :=
    pow_dvd_of_squarefree_mul hell he hQsq hQN
  exact hN_not hNdiv

/-! ## Scaled orbits and the squarefree non-vanishing corollary -/

/-- A scaled orbit satisfies `2 W_k = Q (u+k+1) b_k + W_{k+1}` with
zero-one quotient digits. -/
def ScaledSeq (Q u : Nat) (V b : Nat → Nat) : Prop :=
  ∀ k, (b k = 0 ∨ b k = 1) ∧
    2 * V k = Q * (u + k + 1) * b k + V (k + 1)

def Bits01 (w : List Nat) : Prop := ∀ b ∈ w, b = 0 ∨ b = 1

def ScaledOrbit (Q u : Nat) (V b : Nat → Nat) : Prop :=
  1 ≤ V 0 ∧ V 0 ≤ Q * u ∧ ScaledSeq Q u V b

def firstBits (b : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => b 0 :: firstBits (fun j => b (j + 1)) k

private theorem scaledSeq_shift {Q u : Nat} {V b : Nat → Nat}
    (h : ScaledSeq Q u V b) :
    ScaledSeq Q (u + 1) (fun j => V (j + 1)) (fun j => b (j + 1)) := by
  intro j
  have hj := h (j + 1)
  have hidx : u + 1 + j + 1 = u + (j + 1) + 1 := by omega
  simpa [hidx] using hj

theorem firstBits_length (b : Nat → Nat) : ∀ k, (firstBits b k).length = k := by
  intro k
  induction k generalizing b with
  | zero => rfl
  | succ k ih => simp [firstBits, ih]

theorem firstBits_binary {Q u : Nat} {V b : Nat → Nat}
    (h : ScaledSeq Q u V b) : ∀ k, Bits01 (firstBits b k) := by
  intro k
  induction k generalizing u V b with
  | zero =>
    intro q hq
    simp [firstBits] at hq
  | succ k ih =>
    intro q hq
    simp only [firstBits] at hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact (h 0).1
    · exact ih (u := u + 1) (V := fun j => V (j + 1))
        (b := fun j => b (j + 1)) (scaledSeq_shift h) q hq

theorem scaled_affine {Q u : Nat} {V b : Nat → Nat}
    (h : ScaledSeq Q u V b) : ∀ p : Nat,
    2 ^ p * V 0 = V p + Q * (u * Cw (firstBits b p) + Dw (firstBits b p)) := by
  intro p
  induction p generalizing u V b with
  | zero => simp [firstBits, Cw, Dw]
  | succ p ih =>
    have h0 := (h 0).2
    have hshift : ScaledSeq Q (u + 1) (fun j => V (j + 1)) (fun j => b (j + 1)) :=
      scaledSeq_shift h
    have hrec := ih (u := u + 1) (V := fun j => V (j + 1))
      (b := fun j => b (j + 1)) hshift
    simp only [firstBits]
    simp only [Cw, Dw, firstBits_length]
    rw [Nat.pow_succ]
    calc 2 ^ p * 2 * V 0 = 2 ^ p * (2 * V 0) := by grind
      _ = 2 ^ p * (Q * (u + 1) * b 0 + V 1) := by rw [h0]
      _ = Q * (u + 1) * b 0 * 2 ^ p + 2 ^ p * V 1 := by grind
      _ = Q * (u + 1) * b 0 * 2 ^ p +
            (V (p + 1) + Q * ((u + 1) * Cw (firstBits (fun j => b (j + 1)) p) +
              Dw (firstBits (fun j => b (j + 1)) p))) := by rw [hrec]
      _ = V (p + 1) + Q * (u * (b 0 * 2 ^ p + Cw (firstBits (fun j => b (j + 1)) p)) +
              (b 0 * 2 ^ p + Dw (firstBits (fun j => b (j + 1)) p) +
                Cw (firstBits (fun j => b (j + 1)) p))) := by grind

def ewScaled (Q : Nat) (w : List Nat) (u W : Nat) : Int :=
  let p := w.length
  let h : Int := (hval p : Int)
  let C : Int := (Cw w : Int)
  let D : Int := (Dw w : Int)
  h ^ 2 * (W : Int) - (Q : Int) * h * ((u : Int) * C + D) -
    (Q : Int) * (p : Int) * C

private theorem ewScaled_repeat (Q : Nat) (w : List Nat) (t u W : Nat) :
    (hval w.length : Int) ^ 2 * ewScaled Q (repeatWord w t) u W =
      (hval (t * w.length) : Int) ^ 2 * ewScaled Q w u W := by
  have hW := ew_repeat w t u W
  have h0 := ew_repeat w t u 0
  unfold ew at hW h0
  unfold ewScaled
  rw [repeatWord_length] at hW h0 ⊢
  grind

private theorem repeatWord_bits01 {w : List Nat} (hw : Bits01 w) :
    ∀ t q, q ∈ repeatWord w t → q = 0 ∨ q = 1 := by
  intro t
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

theorem ewScaled_ne_zero_of_word {Q u W : Nat} {w : List Nat}
    (hQ : SquarefreeNat Q) (hbits : Bits01 w) (hlen : 1 ≤ w.length)
    (hW1 : 1 ≤ W) (hWu : W ≤ Q * u) :
    ewScaled Q w u W ≠ 0 := by
  intro hew
  have hp1 : 1 ≤ w.length := hlen
  have h_hpos : 0 < hval w.length := hval_pos hp1
  have h_hposI : (0 : Int) < (hval w.length : Int) := by exact_mod_cast h_hpos
  have hsq : (hval w.length : Int) ^ 2 =
      (hval w.length : Int) * (hval w.length : Int) := by
    rw [show (2 : Nat) = 1 + 1 by omega, Int.pow_add, Int.pow_one]
  have hh2pos : 0 < (hval w.length : Int) ^ 2 := by
    rw [hsq]
    exact Int.mul_pos h_hposI h_hposI
  have hh2ne : (hval w.length : Int) ^ 2 ≠ 0 := by
    rw [hsq]
    have hI : (hval w.length : Int) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt h_hpos
    exact Int.mul_ne_zero hI hI
  have hC_lt : Cw w < 2 ^ w.length := Cw_lt_pow w hbits
  by_cases hC0 : Cw w = 0
  · have hzero : ∀ q ∈ w, q = 0 := Cw_eq_zero w hbits hC0
    obtain ⟨hc, hd⟩ := Dw_all_zero w hzero
    have heq0 : ewScaled Q w u W = (hval w.length : Int) ^ 2 * (W : Int) := by
      unfold ewScaled
      dsimp only
      rw [hc, hd]
      grind
    have hposW : (0 : Int) < (W : Int) := by exact_mod_cast hW1
    have hposprod : 0 < (hval w.length : Int) ^ 2 * (W : Int) :=
      Int.mul_pos hh2pos hposW
    omega
  by_cases hCmax : Cw w = 2 ^ w.length - 1
  · have hall1 : ∀ q ∈ w, q = 1 :=
      Cw_eq_max w hbits (by simpa using hCmax)
    obtain ⟨_, hDone⟩ := Dw_all_one w hall1
    have hCval : Cw w = hval w.length := by
      simpa [hval] using hCmax
    have hDone' : Dw w + w.length = 2 * hval w.length := by
      simpa [hval] using hDone
    have hCdI : (Cw w : Int) = (hval w.length : Int) := by
      exact_mod_cast hCval
    have hDdI : (Dw w : Int) + (w.length : Int) =
        2 * (hval w.length : Int) := by
      exact_mod_cast hDone'
    have heq1 : ewScaled Q w u W =
        (hval w.length : Int) ^ 2 *
          ((W : Int) - (Q : Int) * ((u : Int) + 2)) := by
      unfold ewScaled
      dsimp only
      grind
    have hprod0 : (hval w.length : Int) ^ 2 *
        ((W : Int) - (Q : Int) * ((u : Int) + 2)) = 0 := by
      rw [← heq1]
      exact hew
    have hfac0 : (W : Int) - (Q : Int) * ((u : Int) + 2) = 0 := by
      rcases Int.mul_eq_zero.mp hprod0 with h | h
      · exact False.elim (hh2ne h)
      · exact h
    have hw_eq : W = Q * (u + 2) := by
      have hWInt : (W : Int) = (Q : Int) * ((u : Int) + 2) := by omega
      have hcast : (W : Int) = ((Q * (u + 2) : Nat) : Int) := by
        rw [hWInt]
        push_cast
        congr 1
      exact_mod_cast hcast
    have hQpos : 0 < Q := by have := hQ.1; omega
    have hgt : Q * u < Q * (u + 2) := by
      have h2 : Q * (u + 2) = Q * u + Q * 2 := by grind
      have hq2 : 0 < Q * 2 := Nat.mul_pos hQpos (by decide)
      rw [h2]
      omega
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
  obtain ⟨d, hord⟩ := exists_order_of_odd hBge3 hBodd
  have hdpos : 1 ≤ d := hord.1
  have hdvd_p : d ∣ w.length :=
    order_dvd_of_dvd (by omega : 1 < B) hord hpdiv
  rcases hdvd_p with ⟨t, ht⟩
  have htd : t * d = w.length := by
    rw [Nat.mul_comm]
    exact ht.symm
  have hs_eq : hval d = B * (hval d / B) := by
    exact (Nat.mul_div_cancel' (by simpa [hval] using hord.2.1)).symm
  let k0 := hval d / B
  have hk0pos : 0 < k0 := by
    apply Nat.pos_of_ne_zero
    intro hk0
    dsimp only [k0] at hk0
    have hs0 : hval d = 0 := by
      rw [hs_eq, hk0, Nat.mul_zero]
    have := hval_pos hdpos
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
  have hrep_mem : ∀ q ∈ repeatWord wstar t, q = 0 ∨ q = 1 := by
    have hwstar_bin : Bits01 wstar := by
      intro q hq
      dsimp only [wstar] at hq
      exact natToBits_mem d Cstar q hq
    intro q hq
    exact repeatWord_bits01 hwstar_bin t q hq
  have hweq : w = repeatWord wstar t := by
    apply Cw_inj
    · rw [repeatWord_length, hwstar_len, htd]
    · exact hbits
    · exact hrep_mem
    · exact hCw_rep.symm
  have hew_rep : ewScaled Q (repeatWord wstar t) u W = 0 := by
    rw [← hweq]
    exact hew
  have hrew := ewScaled_repeat Q wstar t u W
  rw [hwstar_len, htd, hew_rep, Int.mul_zero] at hrew
  have hew_star : ewScaled Q wstar u W = 0 := by
    rcases Int.mul_eq_zero.mp hrew.symm with h | h
    · exact False.elim (hh2ne h)
    · exact h
  obtain ⟨ell, e, hell, he1, hpow, hnotpow, hmax⟩ :=
    exists_largest_prime_power hBge3
  have hBC : B * Cw wstar = hval d * v := by
    rw [hCstar_Cw]
    dsimp only [Cstar]
    rw [hs_eq]
    grind
  have heqPeriodic :
      B * hval d * W = Q * (B * (u * Cw wstar + Dw wstar) + d * v) := by
    unfold ewScaled at hew_star
    rw [hwstar_len] at hew_star
    have hBCI : (B : Int) * (Cw wstar : Int) = (hval d : Int) * (v : Int) := by
      exact_mod_cast hBC
    have hfac : (hval d : Int) *
        ((B : Int) * (hval d : Int) * (W : Int) -
          (Q : Int) * ((B : Int) * ((u : Int) * (Cw wstar : Int) +
            (Dw wstar : Int)) + (d : Int) * (v : Int))) = 0 := by
      have hm := congrArg (fun z : Int => (B : Int) * z) hew_star
      rw [Int.mul_zero] at hm
      grind
    have hbracket : (B : Int) * (hval d : Int) * (W : Int) -
        (Q : Int) * ((B : Int) * ((u : Int) * (Cw wstar : Int) +
          (Dw wstar : Int)) + (d : Int) * (v : Int)) = 0 := by
      rcases Int.mul_eq_zero.mp hfac with h | h
      · have hsne : (hval d : Int) ≠ 0 := by
          exact_mod_cast Nat.ne_of_gt (hval_pos hdpos)
        exact False.elim (hsne h)
      · exact h
    have hcast : ((B * hval d * W : Nat) : Int) =
        ((Q * (B * (u * Cw wstar + Dw wstar) + d * v) : Nat) : Int) := by
      push_cast
      omega
    exact_mod_cast hcast
  exact periodic_denom_dvd hBge3 hBodd hell he1 hpow hnotpow hmax hord
    hwstar_len hcop hBC hQ heqPeriodic

/-- Corollary 2.2: finite non-vanishing for a squarefree scaled denominator. -/
theorem ew_ne_zero_squarefree {Q u : Nat} {V b : Nat → Nat}
    (hQ : SquarefreeNat Q) (horb : ScaledOrbit Q u V b)
    {p : Nat} (hp : 1 ≤ p) :
    (hval p : Int) * ((V p : Int) - (V 0 : Int)) -
      (Q : Int) * (p : Int) * (Cw (firstBits b p) : Int) ≠ 0 := by
  intro heq
  let w := firstBits b p
  have hwlen : w.length = p := firstBits_length b p
  have hbits : Bits01 w := firstBits_binary horb.2.2 p
  have hW1 : 1 ≤ V 0 := horb.1
  have hWu : V 0 ≤ Q * u := horb.2.1
  have hEWzero : ewScaled Q w u (V 0) = 0 := by
    have hEWeq : (hval p : Int) * ((V p : Int) - (V 0 : Int)) -
        (Q : Int) * (p : Int) * (Cw w : Int) = ewScaled Q w u (V 0) := by
      unfold ewScaled
      rw [hwlen]
      have haff := congrArg (fun n : Nat => (n : Int)) (scaled_affine horb.2.2 p)
      push_cast at haff
      have hpow_eq : ((2 ^ p : Nat) : Int) = (hval p : Int) + 1 := by
        unfold hval
        have hpowpos : 0 < 2 ^ p := Nat.two_pow_pos p
        omega
      grind
    rw [hEWeq] at heq
    exact heq
  exact ewScaled_ne_zero_of_word hQ hbits (by rwa [hwlen]) hW1 hWu hEWzero

theorem squarefree_three : SquarefreeNat 3 := by
  refine ⟨by decide, ?_⟩
  intro p hp hdiv
  have hp2 : 2 ≤ p := hp.1
  have hle : p * p ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) hdiv
  have hge : 4 ≤ p * p := by
    have hm := Nat.mul_le_mul hp2 hp2
    simpa using hm
  omega

theorem ew_ne_zero_one_third {u : Nat} {V b : Nat → Nat}
    (hu : 1 ≤ u) (hseq : ScaledSeq 3 u V b) (hW0 : V 0 = 1)
    {p : Nat} (hp : 1 ≤ p) :
    (hval p : Int) * ((V p : Int) - 1) -
      (3 : Int) * (p : Int) * (Cw (firstBits b p) : Int) ≠ 0 := by
  have horb : ScaledOrbit 3 u V b := by
    refine ⟨?_, ?_, hseq⟩
    · rw [hW0]
      decide
    · rw [hW0]
      omega
  have h := ew_ne_zero_squarefree squarefree_three horb hp
  simpa [hW0] using h
