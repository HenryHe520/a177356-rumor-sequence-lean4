import H1PeriodTest

namespace RumorH1.SpikeBudget
open RumorH1 RumorH1.CarryTemplate RumorH1.CarryBounds

def phi (x : Nat) := max 1 (2*x)
def fee (x : Nat) := max 1 x
def drain (x e a : Nat) := if e=1 ∧ a>0 ∧ x≤1 then 1 else 0
def charge (c e a : Nat → Nat) (j : Nat) := drain (c j) (e j) (a j)
def cost (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => cost c i n * fee (c (i+n))

theorem positive (c : Nat → Nat) (i n : Nat) : 1 ≤ cost c i n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_pos ih (by unfold fee; omega)

theorem mul_cost (c : Nat → Nat) (i n m : Nat) :
    cost c i (n+m)=cost c i n*cost c (i+n) m := by
  induction m with
  | zero => simp [cost]
  | succ m ih => rw [← Nat.add_assoc,cost,ih,cost,Nat.mul_assoc,Nat.add_assoc i n m]

theorem pay {x e a b : Nat} (h : x+a=e+2*b) :
    2^drain x e a * phi b ≤ phi a * fee x := by
  unfold drain phi fee
  by_cases hx : x ≤ 1
  · rw [Nat.max_eq_left hx,Nat.mul_one]
    split
    · rw [Nat.pow_one]; omega
    · rw [Nat.pow_zero,Nat.one_mul]; omega
  rw [if_neg (by omega),Nat.pow_zero,Nat.one_mul,Nat.max_eq_right (by omega : 1 ≤ x)]
  by_cases ha : a=0
  · rw [ha]; simp only [Nat.mul_zero,Nat.max_eq_left (by decide : 0 ≤ 1),Nat.one_mul]; omega
  rw [Nat.max_eq_right (by omega : 1 ≤ 2*a)]
  have h1 := Nat.mul_le_mul_right x (by omega : 1 ≤ a)
  have h2 := Nat.mul_le_mul_left a (by omega : 1 ≤ x)
  rw [Nat.one_mul] at h1
  rw [Nat.mul_one] at h2
  rw [Nat.mul_assoc]; omega

theorem spent {c e a N} (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat) :
    2^count (charge c e a) i n * phi (a (i+n)) ≤ phi (a i)*cost c i n := by
  induction n with
  | zero => simp [count,cost]
  | succ n ih =>
    rw [count,Nat.pow_add,← Nat.add_assoc i n 1,Nat.mul_assoc,cost]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (pay (ha (i+n) (by omega))))
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem clean {c e a N q r} (ht : Template q r e N) (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat)
    (hc : cost c i n=1) (hd : count (charge c e a) i n=0) :
    (0 < a i → 0 < a (i+n)) ∧
    (a i=0 → a (i+n)=0 ∧ count (diff c e) i n=0) ∧
    (0 < a i → count e i n=0) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [cost] at hc
    have h1 : cost c i n ≤ 1 := by
      have h := Nat.mul_le_mul_left (cost c i n) (show 1 ≤ fee (c (i+n)) by unfold fee; omega)
      rw [Nat.mul_one,hc] at h; exact h
    have h2 := positive c i n
    rw [show cost c i n=1 by omega,Nat.one_mul,fee] at hc
    rw [count,charge,drain] at hd
    have h3 : count (charge c e a) i n=0 := by omega
    obtain ⟨hu,hz,hp⟩ := ih (by omega) h3
    have he := ha (i+n) (by omega)
    have hb := (ht (i+n) (by omega)).2.2.1
    rw [count,count,diff,← Nat.add_assoc i n 1]
    by_cases h : a i=0
    · have := hz h; split <;> omega
    · have := hp (by omega)
      split at hd <;> omega

end RumorH1.SpikeBudget
