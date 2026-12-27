import H1CommonTail

namespace PairDebt

def Earlier (u x : Nat) : Prop :=
  ∃ t, 5 ≤ t ∧ t < u ∧ t%2=1 ∧ run t 1 (u-t) = x ∧ 0<x

def Occupied (u h r : Nat) : Prop :=
  0<r ∧ ∃ x, Earlier u x ∧ run u x h = r

def Basin (u h x : Nat) : Prop :=
  0<x ∧ x<u ∧ run u x h = run u 1 h

def Deadline (u d : Nat) : Prop :=
  ∀ x, Earlier u x → run u x d=0

theorem inside {u x : Nat} (hx : x<u) (n : Nat) : run u x n < u+n := by
  cases n with
  | zero => exact hx
  | succ n => rw [run,Nat.add_succ]; exact Nat.mod_lt _ (by omega)

theorem earlier_bound {u x : Nat} (hx : Earlier u x) : 0<x ∧ x<u := by
  obtain ⟨t,a,b,_,e,p⟩ := hx
  have h := inside (u:=t) (x:=1) (by omega) (u-t)
  omega

theorem stays_zero {u x d : Nat} (hz : run u x d=0) {n : Nat} (hn : d≤n) :
    run u x n=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact hz
  | succ k ih => rw [← Nat.add_assoc,run,ih,Nat.mul_zero,Nat.zero_mod]

theorem same_later {u x y i j : Nat} (h : run u x i = run u y i) (hi : i≤j) :
    run u x j = run u y j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [compose,compose u y,h]

theorem basin_hit {u d : Nat} (hp : 0<run u 1 d) :
    (∃ x, Earlier u x ∧ Basin u d x) ↔
    (∃ i, i≤d ∧ Occupied u i (run u 1 i)) := by
  constructor
  · rintro ⟨x,e,_,_,h⟩
    exact ⟨d,Nat.le_refl _,hp,x,e,h⟩
  · rintro ⟨i,hi,_,x,e,h⟩
    exact ⟨x,e,(earlier_bound e).1,(earlier_bound e).2,same_later h hi⟩

theorem empty_after {u d : Nat} (hd : Deadline u d) {n : Nat} (h : d≤n)
    (r : Nat) : ¬Occupied u n r := by
  rintro ⟨hp,x,e,hx⟩
  have := stays_zero (hd x e) h
  omega

theorem last_positive {u x d : Nat} (hx : x<u)
    (hp : 0<run u x d) (hz : run u x (d+1)=0) :
    2*run u x d=u+d+1 := by
  have e := division (inside hx d)
  rw [run] at hz
  rcases (show bit (u+d) (run u x d)=0 ∨ bit (u+d) (run u x d)=1 by omega) with b|b
  · rw [b,Nat.mul_zero] at e
    omega
  · rw [b,Nat.mul_one] at e
    omega

theorem same_last {u x y d : Nat} (hx : x<u) (hy : y<u)
    (px : 0<run u x d) (py : 0<run u y d)
    (zx : run u x (d+1)=0) (zy : run u y (d+1)=0) :
    run u x d=run u y d := by
  have := last_positive hx px zx
  have := last_positive hy py zy
  omega

theorem record_isolated {u d : Nat} (hd : Deadline u d) (hp : 0<run u 1 d)
    (n : Nat) : ¬Occupied u n (run u 1 n) := by
  rcases Nat.le_total d n with h|h
  · exact empty_after hd h _
  · rintro ⟨_,x,e,hx⟩
    have := same_later hx h
    have := hd x e
    omega

theorem old_last_slot {u d r : Nat} (hd : Deadline u (d+1))
    (hr : Occupied u d r) : 2*r=u+d+1 := by
  obtain ⟨p,x,hx,e⟩ := hr
  rw [← e] at p ⊢
  exact last_positive (earlier_bound hx).2 p (hd x hx)

theorem mirror_last {u d r : Nat} (hu : 1<u)
    (hd : Deadline u (d+1)) (hr : Occupied u d r) :
    run u 1 d+r=u+d+2 ↔ 2*run u 1 d=u+d+3 ∧ run u 1 (d+1)=2 := by
  have e := old_last_slot hd hr
  constructor
  · intro h
    refine ⟨by omega,?_⟩
    have he := division (inside hu d)
    have hi := inside hu (d+1)
    rw [run] at hi ⊢
    rcases (show bit (u+d) (run u 1 d)=0 ∨ bit (u+d) (run u 1 d)=1 by omega) with b|b
    · rw [b,Nat.mul_zero] at he
      omega
    · rw [b,Nat.mul_one] at he
      omega
  · omega

theorem spare {u i d : Nat} (hd : Deadline u d) (hi : i≤d)
    (hp : 0<run u 1 d) (hu : 1<u)
    (cover : ∀ x, 0<x → x<u → 0<run u x d → run u x d=run u 1 d) :
    (∀ x, 0<x → x<u → 0<run u x d → Basin u d x) ∧
    (∃ r, 0<r ∧ r<u+i ∧ ¬Occupied u i r) := by
  constructor
  · exact fun x p h z => ⟨p,h,cover x p h z⟩
  · refine ⟨run u 1 i,?_,inside hu i,record_isolated hd hp i⟩
    apply Nat.pos_of_ne_zero
    intro h
    have := stays_zero (show run u 1 i=0 by omega) hi
    omega

end PairDebt
