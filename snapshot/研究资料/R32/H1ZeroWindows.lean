import H1ReturnRatio

namespace RumorH1.ZeroWindows
open RumorH1 RumorH1.UnitChain RumorH1.SignedTail RumorH1.CarryBounds
  RumorH1.RecordChain RumorH1.LayerCost

/-- Number of marked segments, multiplicity ignored. -/
def marks (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if c i=0 then 0 else 1) + marks c (i+1) n

/-- Initial string of zero digits, stopped at the right boundary. -/
def lead (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if c i=0 then 1+lead c (i+1) n else 0

def price (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^(lead c i (n+1)) + price c (i+1) n

theorem count_cons (c : Nat → Nat) (i n : Nat) :
    count c i (n+1) = c i + count c (i+1) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,ih,count, show i+1+n=i+(n+1) by omega,Nat.add_assoc]

theorem lead_bound {c q D N} (hc : Carry c q D N) (n : Nat)
    {i} (hi : N ≤ i) : 2^(lead c i n) ≤ D i := by
  induction n generalizing i with
  | zero => exact (hc i hi).1
  | succ n ih =>
    rw [lead]
    split
    · rename_i hz
      have he := (hc i hi).2
      rw [hz,Nat.mul_zero] at he
      rw [Nat.pow_add,Nat.pow_one]
      have := ih (i := i+1) (by omega)
      omega
    · exact (hc i hi).1

theorem price_bound {c q D N} (hc : Carry c q D N) (n : Nat)
    {i} (hi : N ≤ i) :
    price c i n + 2*D (i+n) ≤ q*count c i n + 2*D i := by
  induction n generalizing i with
  | zero => simp [price,count]
  | succ n ih =>
    have := lead_bound hc (n+1) hi
    have h := ih (i := i+1) (by omega)
    have he := (hc i hi).2
    rw [price,count_cons,Nat.mul_add,show i+(n+1)=i+1+n by omega]
    omega

private theorem cap {c : Nat → Nat} (i n r : Nat) :
    2^r*n ≤ price c i n + 2^r*((r+1)*marks c i n + min r (lead c i n)) := by
  induction n generalizing i with
  | zero => simp [price,lead,marks]
  | succ n ih =>
    have h := ih (i+1)
    rw [Nat.mul_add (2^r)] at h
    rw [Nat.mul_succ,price,marks,lead]
    split
    · rw [Nat.zero_add,Nat.mul_add (2^r)]
      by_cases hl : lead c (i+1) n < r
      · rw [Nat.min_eq_right (by omega : 1+lead c (i+1) n ≤ r),Nat.mul_add (2^r) 1,Nat.mul_one]
        rw [Nat.min_eq_right (by omega : lead c (i+1) n ≤ r)] at h
        have : 0 ≤ (2:Nat)^(1+lead c (i+1) n) := Nat.zero_le _
        omega
      · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r ≤ 1+lead c (i+1) n)
        rw [Nat.min_eq_left (by omega : r ≤ 1+lead c (i+1) n)]
        rw [Nat.min_eq_left (by omega : r ≤ lead c (i+1) n)] at h
        omega
    · have hm := Nat.mul_le_mul_left (2^r) (Nat.min_le_left r (lead c (i+1) n))
      rw [Nat.mul_add (r+1),Nat.mul_one,Nat.min_eq_right (Nat.zero_le r),Nat.add_zero (r+1+(r+1)*marks c (i+1) n),Nat.mul_add (2^r) (r+1),Nat.mul_succ (2^r) r]
      omega

theorem price_floor (c : Nat → Nat) (i n r : Nat) :
    2^r*n ≤ price c i n + 2^r*((r+1)*(marks c i n+1)) := by
  apply Nat.le_trans (cap i n r)
  rw [Nat.mul_succ (r+1)]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_succ_of_le (Nat.min_le_left _ _)) _)) _

theorem refresh_bound {c q D N} (hc : Carry c q D N) (n r : Nat)
    {i} (hi : N ≤ i) :
    2^r*n + 2*D (i+n) ≤ q*count c i n + 2*D i + 2^r*((r+1)*(marks c i n+1)) := by
  have := price_floor c i n r
  have := price_bound hc n hi
  omega

theorem real_budget {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (ha : HasRatio (s 0) q) :
    ∃ N, ∀ i, N ≤ i → ∃ b, ∀ n g, 2^(g+1) ≤ s i+2 →
      q*(s i+n+g*n) + g*price (digit s) i n ≤ q*s (i+n)+g*b := by
  obtain ⟨N,D,hD⟩ := (ratio_carry (chain_rows hc) hm hq).mp ha
  refine ⟨N,fun i hi => ⟨2*D i,?_⟩⟩
  intro n g hg
  have hp := Nat.mul_le_mul_left g (price_bound hD n hi)
  have hl := Nat.mul_le_mul_left q (block hc i g hg n)
  rw [Nat.mul_add g,Nat.mul_add g,Nat.mul_left_comm g q] at hp
  rw [Nat.mul_add g,← Nat.add_assoc (s i+n),Nat.mul_add q] at hl
  rw [Nat.mul_add q (s i+n)] at hl
  rw [Nat.mul_add q (s i+n)]
  omega

end RumorH1.ZeroWindows
