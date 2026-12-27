import H1Gate

namespace PairDebt

theorem track {m x : Nat} (h : Nat) (hx : x<m) :
    ∃ c d : Nat, 2^h*x=m*c+d+run m x h ∧ d+h+2≤2^(h+1) ∧ (d=0 → c=0) := by
  induction h with
  | zero => exact ⟨0,0,by simp [run],by decide,by simp⟩
  | succ h ih =>
    obtain ⟨c,d,e,hd,hc⟩ := ih
    have he := division (interior hx h)
    rw [run,Nat.pow_succ,Nat.mul_right_comm,e,Nat.pow_succ _ (h+1)]
    rcases (show bit (m+h) (run m x h)=0 ∨ bit (m+h) (run m x h)=1 by omega) with hb|hb
    · rw [hb,Nat.mul_zero] at he
      refine ⟨2*c,2*d,?_,by omega,by omega⟩
      rw [Nat.mul_left_comm m]
      omega
    · rw [hb,Nat.mul_one] at he
      refine ⟨2*c+1,2*d+h+1,?_,by omega,by omega⟩
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm m]
      omega

theorem delay {m x h : Nat} (hx : x<m) (hp : 0<x)
    (he : 2 ∣ x) (hm : 2^(h+1) ∣ m) : 0<run m x h := by
  obtain ⟨c,d,e,hd,hc⟩ := track h hx
  apply Nat.pos_of_ne_zero
  intro hz
  have hv : 2^(h+1) ∣ 2^h*x := by rw [Nat.pow_succ];exact Nat.mul_dvd_mul_left _ he
  have hu : 2^(h+1) ∣ m*c := by
    obtain ⟨q,hq⟩ := hm
    exact ⟨q*c,by rw [hq,Nat.mul_assoc]⟩
  have hw : 2^(h+1) ∣ d := by
    have eq : d=2^h*x-m*c := by omega
    rw [eq]
    exact Nat.dvd_sub hv hu
  have eq : d=0 := by
    by_cases q : d=0
    · exact q
    · have := Nat.le_of_dvd (show 0<d by omega) hw
      omega
  rw [hc eq,Nat.mul_zero] at e
  have := Nat.mul_pos (Nat.two_pow_pos h) hp
  omega

end PairDebt
