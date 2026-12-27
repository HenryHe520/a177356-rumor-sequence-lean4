import H1SpikeBudget

namespace RumorH1.BlockBudget
open RumorH1 RumorH1.CarryTemplate RumorH1.CarryBounds RumorH1.SpikeBudget
  RumorH1.PeriodTest RumorH1.PeriodicDigits RumorH1.SignedTail RumorH1.RecordChain RumorH1.UnitChain

def bad (c e : Nat → Nat) (i k : Nat) : Nat :=
  if count (diff c e) i k = 0 then 0 else 1

def blocks (c e : Nat → Nat) (i k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => blocks c e i k n + bad c e (i+k*n) k

theorem mass_zero {e : Nat → Nat} {i k} (hz : count e i k=0) :
    mass (fun j => e (i+j)) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [count] at hz
    rw [mass,ih (by omega),show e (i+k)=0 by omega,Nat.mul_zero]

theorem nonempty {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k-1)
    (hk : 1 ≤ k) {i} (hi : N ≤ i) : 0 < count e i k := by
  apply Classical.byContradiction; intro h
  have he := telescope ht hi k
  rw [state_period ht hp hi,mass_zero (show count e i k=0 by omega),Nat.mul_zero] at he
  have hu := Nat.mul_le_mul_right (r i) (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
  have := (ht i hi).1
  rw [Nat.pow_one] at hu; omega

theorem single {q r e N c a k} (ht : Template q r e N) (ha : Adjustment c e a N)
    {i} (hi : N ≤ i) (he : 0 < count e i k) :
    2^bad c e i k ≤ 2^count (charge c e a) i k * cost c i k := by
  have hc := positive c i k
  have hx := Nat.mul_le_mul_left (2^count (charge c e a) i k) hc
  rw [Nat.mul_one] at hx
  have hf := Nat.mul_le_mul_right (cost c i k)
    (show 1 ≤ 2^count (charge c e a) i k from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at hf
  by_cases hd : 0 < count (charge c e a) i k
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show bad c e i k ≤ count (charge c e a) i k by unfold bad; split <;> omega)) hx
  by_cases hb : 2 ≤ cost c i k
  · unfold bad; split <;> simp only [Nat.pow_zero,Nat.pow_one] <;> omega
  obtain ⟨_,h0,h1⟩ := clean ht ha hi k (by omega) (by omega)
  have hz : a i=0 := by omega
  rw [bad,if_pos (h0 hz).2,Nat.pow_zero]; omega

theorem many {q r e N c a k} (ht : Template q r e N) (ha : Adjustment c e a N)
    (hp : q ∣ 2^k-1) (hk : 1 ≤ k) {i} (hi : N ≤ i) (n : Nat) :
    2^blocks c e i k n ≤ 2^count (charge c e a) i (k*n) * cost c i (k*n) := by
  induction n with
  | zero => simp [count,cost,blocks]
  | succ n ih =>
    have hj : N ≤ i+k*n := by omega
    have hs := single ht ha hj (nonempty ht hp hk hj)
    rw [blocks,Nat.pow_add,Nat.mul_succ,count_add,mul_cost,Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul ih hs

theorem budget {q r e N c a k} (ht : Template q r e N) (ha : Adjustment c e a N)
    (hp : q ∣ 2^k-1) (hk : 1 ≤ k) {i} (hi : N ≤ i) (n : Nat) :
    2^blocks c e i k n * phi (a (i+k*n)) ≤ phi (a i) * cost c i (k*n)^2 := by
  apply Nat.le_trans (Nat.mul_le_mul_right _ (many ht ha hp hk hi n))
  rw [Nat.mul_right_comm,Nat.pow_two,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (spent ha hi _)

theorem real_budget {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (hr : HasRatio (s 0) q) :
    ∃ N r e a, Template q r e N ∧ Adjustment (digit s) e a N ∧
      ∀ k, 1 ≤ k → q ∣ 2^k-1 → ∀ i, N ≤ i → ∀ n,
      2^blocks (digit s) e i k n * phi (a (i+k*n)) ≤ phi (a i) * cost (digit s) i (k*n)^2 := by
  obtain ⟨N,r,e,a,ht,ha⟩ := (real_iff hc hm hq).mp hr
  exact ⟨N,r,e,a,ht,ha,fun _ hk hp _ hi n => budget ht ha hp hk hi n⟩

end RumorH1.BlockBudget
