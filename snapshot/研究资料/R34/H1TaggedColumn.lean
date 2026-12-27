import H1ResetReadout

namespace RumorH1.TaggedColumn
open RumorH1 RumorH1.Columns RumorH1.MirrorCount RumorH1.SmallHit

/-- First-factor evaluation at residual 2. The actual state z selects the
    factors to mark. The formal residual x follows both choices. -/
def tagged (Y t z x : Nat) : Nat → Nat
  | 0 => if x=2 then 1 else 0
  | h+1 =>
    let v := 2*z%(t+1)
    tagged Y (t+1) v (2*x) h +
      if t+1 ≤ 2*x then (if v=2 then Y else 1)*tagged Y (t+1) v (2*x-(t+1)) h else 0

theorem plain (t z x h : Nat) : tagged 1 t z x h = col t x h 2 := by
  induction h generalizing t z x with
  | zero => rw [tagged,col_nil]
  | succ h ih => simp only [tagged,col_head,ih,ite_self,Nat.one_mul]

theorem dead (Y t z h : Nat) : tagged Y t z 0 h = 0 := by
  induction h generalizing t z with
  | zero => rfl
  | succ h ih => simp [tagged,ih]

theorem outside {t x} (ht : 1 ≤ t) (hx : t+2 ≤ x) (Y z h : Nat) :
    tagged Y t z x h = 0 := by
  induction h generalizing t x z with
  | zero => rw [tagged,if_neg (by omega)]
  | succ h ih =>
    rw [tagged,if_pos (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]
    simp

theorem center {t z} (ht : 4 ≤ t) (hc : 2*z=t+2) (Y h : Nat) :
    tagged Y t z z (h+1) =
    tagged Y (t+1) 1 1 h + tagged Y (t+1) 1 (t+2) h := by
  have he : 2*z%(t+1)=1 := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
  rw [tagged,he,if_pos (by omega),hc,show t+2-(t+1)=1 by omega]
  simp [Nat.add_comm]

theorem continue_pair {t z v} (ht : 4 ≤ t) (_hz : 1 ≤ z) (hu : z ≤ t)
    (he : v=2*z%(t+1)) (hv : 2 ≤ v) (Y h : Nat) :
    tagged Y t z z (h+1) =
      (if 2*z=t+3 then Y else 1)*tagged Y (t+1) v v h ∧
    tagged Y t z (t+2-z) (h+1) =
      (if z=1 then Y else 1)*tagged Y (t+1) v (t+3-v) h := by
  rw [tagged,tagged,← he]
  by_cases hl : 2*z<t+1
  · rw [Nat.mod_eq_of_lt hl] at he
    rw [if_neg (by omega : ¬t+1 ≤ 2*z),if_pos (by omega : t+1 ≤ 2*(t+2-z)),
      outside (by omega) (by omega : t+1+2 ≤ 2*(t+2-z)),
      if_neg (by omega : 2*z ≠ t+3),show 2*(t+2-z)-(t+1)=t+3-v by omega]
    by_cases h1 : z=1
    · rw [if_pos h1,if_pos (by omega : v=2),← he]; simp
    · rw [if_neg h1,if_neg (by omega : v ≠ 2),← he]; simp
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he
  rw [if_pos (by omega : t+1 ≤ 2*z),outside (by omega) (by omega : t+1+2 ≤ 2*z),
    ← he,if_neg (by omega : z ≠ 1),show 2*(t+2-z)=t+3-v by omega]
  have hm : (if 2*z=t+3 then Y else 1)=(if v=2 then Y else 1) := by
    split <;> split <;> omega
  rw [hm]
  by_cases hh : t+1 ≤ t+3-v
  · rw [if_pos hh,show t+3-v-(t+1)=0 by omega,dead]; simp
  · rw [if_neg hh]; simp

end RumorH1.TaggedColumn
