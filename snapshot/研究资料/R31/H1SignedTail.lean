import H1TailResidues

namespace RumorH1.SignedTail
open RumorH1 RumorH1.RecordChain RumorH1.TailResidues RumorH1.KernelSplit
  RumorH1.Adjacent RumorH1.UnitChain

def digit (s : Nat → Nat) (i : Nat) := total (s i) (s (i+1)-s i)

def mass (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => mass c n + 2^n*c n

/-- q times the limiting value is b-a. No signed division is needed. -/
def Ratio (u q a b : Nat) : Prop :=
  ∀ n, ∃ h, ∀ k, h ≤ k → (q*total u k+a) % (2^n) = b % (2^n)

def Congruences (c : Nat → Nat) (q a b : Nat) : Prop :=
  ∀ n, (q*mass c n+a) % (2^n) = b % (2^n)

theorem real_digit {s} (hc : Chain s) (i : Nat) :
    digit s i = K0 (s i) (s (i+1)-s i) := by
  have := (chain_run hc i).2.1.1
  have h := (edge_link (by omega) ((chain_rows hc).2.1 i)).mp (hc.2 i)
  rw [digit,total,h,Nat.zero_add]

theorem prefix_eq {s} (hr : Rows s) (n k : Nat) :
    total (s 0) (s n - s 0 + k) = mass (digit s) n + 2^n * total (s n) k := by
  have hle : ∀ i, s 0 ≤ s i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => have := (hr.2.1 i).1; omega
  induction n generalizing k with
  | zero => simp [mass]
  | succ n ih =>
    have := hle n
    have := hr.1.1
    have := (hr.2.1 n).1
    rw [show s (n+1)-s 0+k = s n-s 0+(s (n+1)-s n+k) by omega,ih,
      total_step (by omega) (hr.2.1 n),mass,digit,Nat.mul_add,Nat.pow_succ,
      Nat.mul_assoc,Nat.add_assoc]

theorem prefix_mod {s} (hr : Rows s) (n q a k : Nat) (hk : s n-s 0 ≤ k) :
    (q*total (s 0) k+a) % (2^n) = (q*mass (digit s) n+a) % (2^n) := by
  rw [show k=s n-s 0+(k-(s n-s 0)) by omega,prefix_eq hr,Nat.mul_add,
    Nat.add_right_comm,Nat.mul_left_comm q (2^n),Nat.add_mul_mod_self_left]

theorem ratio_iff {s} (hr : Rows s) (q a b : Nat) :
    Ratio (s 0) q a b ↔ Congruences (digit s) q a b := by
  constructor
  · intro h n
    obtain ⟨k,hk⟩ := h n
    rw [← prefix_mod hr n q a (s n-s 0+k) (by omega)]
    exact hk _ (by omega)
  · intro h n
    refine ⟨s n-s 0,fun k hk => ?_⟩
    rw [prefix_mod hr n q a k hk,h n]

def Frequent (c : Nat → Nat) : Prop := ∀ n, ∃ i, n < i ∧ 0 < c i

theorem frequent_of_often {s} (hm : Often s) : Frequent (digit s) := by
  intro n
  obtain ⟨i,hi,h⟩ := hm n
  refine ⟨i,hi,?_⟩
  unfold Mark at h
  unfold digit total
  omega

def Carry (c : Nat → Nat) (q : Nat) (D : Nat → Nat) (N : Nat) : Prop :=
  ∀ i, N ≤ i → 1 ≤ D i ∧ 2*D (i+1)=D i+q*c i

private theorem large_mass {c} (hc : Frequent c) (q a b : Nat) (hq : 1 ≤ q) :
    ∃ N, ∀ i, N ≤ i → b < q*mass c i+a := by
  obtain ⟨i,hi,h⟩ := hc b
  have hb : b < 2^i := Nat.lt_trans hi Nat.lt_two_pow_self
  have hm := Nat.mul_le_mul_left (2^i) (show 1 ≤ c i from h)
  rw [Nat.mul_one] at hm
  refine ⟨i+1,?_⟩
  intro k hk
  have hle : mass c (i+1) ≤ mass c k := by
    induction hk with
    | refl => omega
    | @step j _ ih => exact Nat.le_trans ih (by rw [mass]; omega : mass c j ≤ mass c (j+1))
  have hm' := Nat.mul_le_mul_right (mass c k) hq
  rw [Nat.one_mul] at hm'
  rw [mass] at hle
  omega

/-- An ordinary numerator of either sign gives a strictly positive carry eventually. -/
theorem carry_of_ratio {c q a b} (hc : Frequent c) (hq : 1 ≤ q)
    (hr : Congruences c q a b) :
    ∃ N D, Carry c q D N ∧ ∀ i, N ≤ i → q*mass c i+a = b+2^i*D i := by
  obtain ⟨N,hN⟩ := large_mass hc q a b hq
  let D := fun i => (q*mass c i+a)/(2^i)-b/(2^i)
  have he : ∀ i, N ≤ i → q*mass c i+a=b+2^i*D i := by
    intro i hi
    have h1 := Nat.mod_add_div (q*mass c i+a) (2^i)
    rw [hr i] at h1
    have h2 := Nat.mod_add_div b (2^i)
    have := hN i hi
    unfold D
    rw [Nat.mul_sub]
    omega
  refine ⟨N,D,?_,he⟩
  intro i hi
  have he0 := he i hi
  constructor
  · have := hN i hi
    by_cases hz : D i=0
    · rw [hz,Nat.mul_zero] at he0; omega
    omega
  · have he1 := he (i+1) (by omega)
    rw [mass,Nat.mul_add,Nat.mul_left_comm q (2^i),Nat.pow_succ,Nat.mul_assoc] at he1
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^i)
    rw [Nat.mul_add]
    omega

theorem carry_suffices {c q D N} (hc : Carry c q D N) :
    Congruences c q (2^N*D N) (q*mass c N) := by
  have he : ∀ i, N ≤ i → q*mass c i+2^N*D N=q*mass c N+2^i*D i := by
    intro i hi
    induction hi with
    | refl => rfl
    | @step j hj ih =>
      rw [mass,Nat.mul_add,Nat.mul_left_comm q (2^j),Nat.pow_succ,Nat.mul_assoc,
        (hc j hj).2,Nat.mul_add]
      omega
  intro n
  have h := he (N+n) (by omega)
  have aux : ∀ k, n ≤ k → (q*mass c k+2^N*D N) % 2^n =
      (q*mass c n+2^N*D N) % 2^n := by
    intro k hk
    induction hk with
    | refl => rfl
    | @step j hj ih =>
      obtain ⟨v,hv⟩ := Nat.pow_dvd_pow 2 hj
      rw [mass,Nat.mul_add,Nat.add_right_comm,hv,Nat.mul_assoc (2^n) v,Nat.mul_left_comm q (2^n),Nat.add_mul_mod_self_left,ih]
  rw [← aux (N+n) (by omega),h,Nat.pow_add,Nat.mul_comm (2^N) (2^n),
    Nat.mul_assoc,Nat.add_mul_mod_self_left]

end RumorH1.SignedTail
