import H1CommonTail

namespace PairDebt

/-- Predicate on the image of the whole strict layer n, including zero. -/
def Has (n i y : Nat) := ∃ x, x<n ∧ run n x i=y

theorem has_step {n i y : Nat} (h : y<n+i+1)
    (p : (y%2=0 ∧ Has n i (y/2)) ∨
       ((y+(n+i+1))%2=0 ∧ Has n i ((y+(n+i+1))/2))) : Has n (i+1) y := by
  rcases p with ⟨hp,x,hx,e⟩ | ⟨hp,x,hx,e⟩
  · refine ⟨x,hx,?_⟩
    rw [run,e,show 2*(y/2)=y by omega,Nat.mod_eq_of_lt h]
  · refine ⟨x,hx,?_⟩
    rw [run,e,show 2*((y+(n+i+1))/2)=y+(n+i+1) by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt h]

theorem image_one {n y : Nat} (hy : y<n+1) (hn : n%32=16) (he : y+2≠n+1) :
    Has n 1 y := by
  apply has_step (i:=0) hy
  by_cases h : y%2=0
  · exact .inl ⟨h,y/2,by omega,rfl⟩
  · exact .inr ⟨by omega,(y+(n+0+1))/2,by omega,rfl⟩

theorem image_two {n y : Nat} (hy : y<n+2) (hn : n%32=16) (he : y%2=0) :
    Has n 2 y := by
  apply has_step (i:=1) hy
  exact .inl ⟨he,image_one (by omega) hn (by omega)⟩

theorem image_three {n y : Nat} (hy : y<n+3) (hn : n%32=16)
    (he : y%4≤1) (hb : y+2≠n+3) : Has n 3 y := by
  apply has_step (i:=2) hy
  by_cases h : y%2=0
  · exact .inl ⟨h,image_two (by omega) hn (by omega)⟩
  · exact .inr ⟨by omega,image_two (by omega) hn (by omega)⟩

theorem image_four {n y : Nat} (hy : y<n+4) (hn : n%32=16)
    (he : y%2=0) (hb : y+6≠n+4) : Has n 4 y := by
  apply has_step (i:=3) hy
  by_cases h : (y/2)%4≤1
  · exact .inl ⟨he,image_three (by omega) hn h (by omega)⟩
  · exact .inr ⟨by omega,image_three (by omega) hn (by omega) (by omega)⟩

theorem image_five {n y : Nat} (hy : y<n+5) (hn : n%32=16)
    (he : y%4=0 ∨ y%4=3) (hb : y+2≠n+5) (hc : y+14≠n+5) : Has n 5 y := by
  apply has_step (i:=4) hy
  rcases he with h|h
  · exact .inl ⟨by omega,image_four (by omega) hn (by omega) (by omega)⟩
  · exact .inr ⟨by omega,image_four (by omega) hn (by omega) (by omega)⟩

def Box (b x y : Nat) := y=x ∨ y=x+b ∨ y=x+(4*b-1) ∨ y=x+(4*b-1)+b

theorem choose_five {n b x : Nat} (hn : n%32=16) (hb : n+8=8*b)
    (h : x+(4*b-1)+b<n+5) :
    ∃ y, Box b x y ∧ Has n 5 y := by
  by_cases hx : x%4=3
  · exact ⟨x,.inl rfl,image_five (by omega) hn (.inr hx) (by omega) (by omega)⟩
  by_cases hx0 : x%4=0
  · exact ⟨x,.inl rfl,image_five (by omega) hn (.inl hx0) (by omega) (by omega)⟩
  by_cases hx1 : x%4=1
  · exact ⟨x+b,.inr (.inl rfl),image_five (by omega) hn (.inl (by omega)) (by omega) (by omega)⟩
  exact ⟨x+(4*b-1)+b,.inr (.inr (.inr rfl)),
    image_five h hn (.inl (by omega)) (by omega) (by omega)⟩

theorem box_step {t b x y : Nat} (ht : t+3=8*b) (hx : x<3*b-2)
    (hh : x<b ∨ 2*b≤x) (h : Box b x y) : run t y 3=run t x 3 := by
  have shift (p : Nat) : run t (p+(4*b-1)) 3=run t p 3 := by
    rw [show 3=1+2 by decide,compose,compose t p]
    have e : 2*(p+(4*b-1))=2*p+(t+1) := by omega
    simp only [run,e,Nat.add_mod_right]
  have shiftB : run t (x+b) 3=run t x 3 := by
    simp only [run]
    rw [Nat.mod_eq_of_lt (show 2*(x+b)<t+1 by omega),
        Nat.mod_eq_of_lt (show 2*x<t+1 by omega)]
    by_cases h0 : 4*x<t+2
    · have e : 4*(x+b)<t+2 := by omega
      rw [Nat.mod_eq_of_lt (show 2*(2*(x+b))<t+2 by omega),
          Nat.mod_eq_of_lt (show 2*(2*x)<t+2 by omega)]
      rw [show 2*(2*(2*(x+b)))=2*(2*(2*x))+(t+3) by omega,Nat.add_mod_right]
    · rw [Nat.mod_eq_sub_mod (show t+2≤2*(2*(x+b)) by omega),
          Nat.mod_eq_sub_mod (show t+2≤2*(2*x) by omega),
          Nat.mod_eq_of_lt (show 2*(2*(x+b))-(t+2)<t+2 by omega),
          Nat.mod_eq_of_lt (show 2*(2*x)-(t+2)<t+2 by omega)]
      rw [show 2*(2*(2*(x+b))-(t+2))=2*(2*(2*x)-(t+2))+(t+3) by omega,Nat.add_mod_right]
  rcases h with rfl|rfl|rfl|rfl
  · rfl
  · exact shiftB
  · exact shift x
  · rw [Nat.add_right_comm,shift,shiftB]

theorem five_transfer {n b x : Nat} (hn : n%32=16) (hb : n+8=8*b)
    (hx : x<3*b-2) (hh : x<b ∨ 2*b≤x) :
    ∃ v, v<n ∧ ∀ y, Box b x y → ∀ k,
      run n v (8+k)=run (n+5) y (3+k) := by
  obtain ⟨z,ez,v,hv,e⟩ := choose_five (x:=x) hn hb (by omega)
  have ht : n+5+3=8*b := by omega
  refine ⟨v,hv,fun y hy k => ?_⟩
  rw [show 8=5+3 by decide, Nat.add_assoc, compose, e, compose (n+5) z,
      compose (n+5) y, box_step ht hx hh ez, box_step ht hx hh hy]

theorem growing_gap (j g : Nat) (h : 3≤g) : g+3*j≤2^j*g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega

theorem exact_kill {m x g j : Nat} (hx : x+g=m+2) (hg : 3≤g)
    (he : 2^j*g=m+j+2) :
    run m x j=0 ∧ ∀ i, i<j → 0<run m x i := by
  induction j generalizing m x g with
  | zero =>
    simp at he
    simp [run]; omega
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at he
    have := growing_gap j (2*g) (by omega)
    have eq : 2*x%(m+1)=2*x-(m+1) := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    obtain ⟨h,p⟩ := ih (m:=m+1) (x:=2*x%(m+1)) (g:=2*g)
      (by omega) (by omega) (by omega)
    refine ⟨by rw [restart];exact h,?_⟩
    intro i hi
    cases i with
    | zero => rw [run];omega
    | succ i => rw [restart];exact p i (by omega)

end PairDebt
