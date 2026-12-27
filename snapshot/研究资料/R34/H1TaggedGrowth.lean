import H1PlateauProduct

namespace RumorH1.TaggedGrowth
open RumorH1 RumorH1.UnitChain RumorH1.SignedTail RumorH1.CarryBounds
  RumorH1.PlateauProduct RumorH1.ZeroWindows

/-- The lower bound is exact at multiplicities 0 and 1. -/
theorem one_lower (m : Nat) : 3*4^m ≤ (2^m+2)*3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h : (2^m+2)*4 ≤ (2^(m+1)+2)*3 := by
      have : 0 < (2:Nat)^m := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]; omega
    rw [Nat.pow_succ 4,Nat.pow_succ 3,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right 4 ih)
    rw [Nat.mul_right_comm,← Nat.mul_assoc,Nat.mul_right_comm (2^(m+1)+2)]
    exact Nat.mul_le_mul_right _ h

theorem one_upper (m : Nat) : 2^m+2 ≤ 3*2^m := by
  have : 0 < (2:Nat)^m := Nat.pow_pos (by decide)
  omega

theorem one_marks (m : Nat) : 2^m+2 ≤ 3*2^(m-(if m=0 then 0 else 1)) +
    2^(m-(if m=0 then 0 else 1)) := by
  cases m with
  | zero => decide
  | succ m =>
    have : 0 < (2:Nat)^m := Nat.pow_pos (by decide)
    rw [if_neg (by omega),Nat.add_sub_cancel,Nat.pow_succ]
    omega

theorem lower (c : Nat → Nat) (n : Nat) :
    3^n*4^count c 0 n ≤ factors 2 c n * 3^count c 0 n := by
  induction n with
  | zero => simp [factors,count]
  | succ n ih =>
    rw [count,Nat.zero_add,factors,Nat.pow_succ,Nat.pow_add,Nat.pow_add,
       Nat.mul_mul_mul_comm (3^n),Nat.mul_mul_mul_comm (factors 2 c n)]
    exact Nat.mul_le_mul ih (one_lower _)

theorem upper (c : Nat → Nat) (n : Nat) :
    factors 2 c n ≤ 3^n*2^count c 0 n := by
  induction n with
  | zero => simp [factors,count]
  | succ n ih =>
    rw [count,Nat.zero_add,factors,Nat.pow_succ,Nat.pow_add,Nat.mul_mul_mul_comm (3^n)]
    exact Nat.mul_le_mul ih (one_upper _)

theorem bounds {s} (hc : Chain s) (n : Nat) :
    let C := count (digit s) 0 n
    let F := pair 2 (s 0) (s n-s 0+1)
    3^n*4^C ≤ F*3^C ∧ F ≤ 3^n*2^C := by
  dsimp only
  rw [endpoint hc]
  exact ⟨lower ..,upper ..⟩

end RumorH1.TaggedGrowth
