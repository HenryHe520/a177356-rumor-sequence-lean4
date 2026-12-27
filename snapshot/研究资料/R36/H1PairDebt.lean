import Std

namespace PairDebt

/-- m is the current absolute layer. -/
def run (m x : Nat) : Nat → Nat
  | 0 => x
  | h+1 => 2*run m x h % (m+h+1)

def bit (m x : Nat) : Nat := if 2*x < m+1 then 0 else 1

theorem division {m x : Nat} (hx : x < m) :
    2*x = (m+1)*bit m x + 2*x%(m+1) ∧ bit m x ≤ 1 := by
  unfold bit
  split
  · rw [Nat.mod_eq_of_lt (by omega),Nat.mul_zero]; omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.mul_one]; omega

theorem restart (m x h : Nat) :
    run m x (h+1) = run (m+1) (2*x%(m+1)) h := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    conv => rhs; rw [run]
    rw [run,ih,show m+(h+1)=m+1+h by omega]

/-- Denominator 2^(j+4), the signed pair is -2r at j+1 and 8r at j+3. -/
theorem signed_pair (j r : Nat) :
    8*r*(j+5) = 16*r+4*(2*r)*(j+3) := by
  simp only [Nat.mul_add,Nat.mul_assoc]; omega

/-- Clear denominator 2^(j+6) after writing two digits. -/
theorem preserve {j r a b t : Nat} (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    32*r*(j+5)+4*(2*t)*(j+5) =
    16*(2*r)*(j+3)+32*(j+2)*a+16*(j+3)*b+8*t*(j+7) := by
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.add_mul] at h ⊢
  omega

theorem pair {j r : Nat} (hr : r < j+1) :
    ∃ a b t : Nat, a ≤ 1 ∧ b ≤ 1 ∧ t < j+3 ∧
      4*r=2*(j+2)*a+(j+3)*b+t ∧ run (j+1) r 2=t ∧
      32*r*(j+5)+4*(2*t)*(j+5) =
      16*(2*r)*(j+3)+32*(j+2)*a+16*(j+3)*b+8*t*(j+7) := by
  obtain ⟨ha,ha'⟩ := division hr
  let y := 2*r%(j+2)
  let t := 2*y%(j+3)
  have hy : y < j+2 := Nat.mod_lt _ (by omega)
  obtain ⟨hb,hb'⟩ := division hy
  have he : 4*r=2*(j+2)*bit (j+1) r+(j+3)*bit (j+2) y+t := by
    rw [Nat.mul_assoc]
    change 2*r=(j+2)*bit (j+1) r + y at ha
    change 2*y=(j+3)*bit (j+2) y + t at hb
    omega
  exact ⟨_,_,_,ha',hb',Nat.mod_lt _ (by omega),he,rfl,preserve he⟩

theorem two_bit_shadow {j r : Nat} (hr : r < j+1) :
    ∃ d : Nat, d ≤ 3 ∧
      4*r ≤ d*(j+3)+run (j+1) r 2 ∧ d*(j+3)+run (j+1) r 2 ≤ 4*r+2 := by
  obtain ⟨a,b,t,ha,hb,_,he,h,_⟩ := pair hr
  refine ⟨2*a+b,by omega,?_⟩
  rw [h,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm a,Nat.mul_comm b]
  rw [show j+3=(j+2)+1 by omega,Nat.add_mul (j+2) 1 a,Nat.one_mul,Nat.mul_assoc] at *
  omega

end PairDebt
