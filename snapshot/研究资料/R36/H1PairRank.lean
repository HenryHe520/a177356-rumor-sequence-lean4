import H1PairDebt

namespace PairDebt

def defect (j r a b : Nat) : Nat :=
  let d := 2*a+b
  Int.natAbs (9*(r:Int)-3*(d:Int)*((j:Int)+3)+6*(a:Int)-2*(d:Int))

def rank (j r a b : Nat) :=
  let g := defect j r a b
  9*(j+3) - g + 19*(7-g)

theorem bounded {j r a b : Nat} (hr : r<j+1) (ha : a≤1) (hb : b≤1) :
    defect j r a b ≤ 9*(j+3) ∧ (0 < r → 0 < defect j r a b) := by
  rcases (show a=0 ∨ a=1 by omega) with h|h <;>
    rcases (show b=0 ∨ b=1 by omega) with t|t <;>
    simp [defect,h,t] <;> omega

theorem expands {j r a b t : Nat} (ha : a≤1) (hb : b≤1)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    defect (j+2) t a b = 4*defect j r a b := by
  rcases (show a=0 ∨ a=1 by omega) with u|u <;>
    rcases (show b=0 ∨ b=1 by omega) with v|v <;>
    simp [defect,u,v] at h ⊢ <;> omega

theorem drops {j r a b t : Nat} (hr : r<j+1) (hp : 0<r)
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    rank (j+2) t a b < rank j r a b := by
  have h1 := (bounded hr ha hb).2 hp
  have h2 := (bounded (j:=j+2) ht ha hb).1
  have h3 := expands ha hb h
  simp only [rank]
  omega

theorem paid_switch {j r a b t : Nat} (hr : r<j+1) (hp : 0<r)
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) (c d : Nat) :
    rank (j+2) t c d + 1 ≤ rank j r a b +
      (rank (j+2) t c d - rank (j+2) t a b) := by
  have := drops hr hp ha hb ht h
  omega

theorem active_floor {j r a b t : Nat}
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t) :
    27*j+63 ≤ 4*rank j r a b := by
  have hu : 4*defect j r a b ≤ 9*(j+5) := by
    rcases (show a=0 ∨ a=1 by omega) with u|u <;>
      rcases (show b=0 ∨ b=1 by omega) with v|v <;>
      simp [defect,u,v] at h ⊢ <;> omega
  simp only [rank]; omega

theorem cutoff {i j r a b t : Nat}
    (ha : a≤1) (hb : b≤1) (ht : t<j+3)
    (h : 4*r=2*(j+2)*a+(j+3)*b+t)
    (hd : rank j r a b < rank i 1 0 0) : 3*j ≤ 4*i := by
  have hl := active_floor ha hb ht h
  have h0 : rank i 1 0 0=9*(i+2) := by
    have : defect i 1 0 0 = 9 := by simp [defect]
    simp only [rank,this]; omega
  omega

end PairDebt
