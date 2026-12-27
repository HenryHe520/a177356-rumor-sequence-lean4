import H1Isolation

namespace PairDebt

/-- Codes are in forward time order. -/
def weight (t : Nat) : List Nat → Nat
  | [] => 0
  | b::v => 2^v.length*((t+1)*b)+weight (t+1) v

def Digits (v : List Nat) := ∀ b ∈ v, b≤1

theorem encode {t x : Nat} (hu : x<t) (h : Nat) :
    ∃ v, v.length=h ∧ Digits v ∧ 2^h*x = weight t v + run t x h := by
  induction h generalizing t x with
  | zero => exact ⟨[],rfl,by simp [Digits],by simp [weight,run]⟩
  | succ h ih =>
    have a := division hu
    obtain ⟨v,e,d,r⟩ := ih (t:=t+1) (x:=2*x%(t+1)) (Nat.mod_lt _ (by omega))
    refine ⟨bit t x::v,by simp [e],?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with q|q
      · exact q ▸ a.2
      · exact d _ q
    · rw [Nat.pow_succ,Nat.mul_assoc,a.1,weight,e,restart,Nat.mul_add,r]
      omega

theorem decode_aux {v : List Nat} {t x r C : Nat} (hc : 3≤C) (d : Digits v)
    (e : 2^v.length*x=weight t v+r) (hr : 0<r)
    (gap : r+C*2^v.length ≤ t+v.length+2) :
    0<x ∧ x+C ≤ t+2 ∧ run t x v.length=r := by
  induction v generalizing t x C with
  | nil =>
    simp [weight] at e
    simp [run] at gap ⊢
    omega
  | cons b v ih =>
    have hb : b≤1 := d b (by simp)
    have hv : Digits v := fun c hc => d c (by simp [hc])
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,weight] at e
    rw [List.length_cons,Nat.pow_succ] at gap
    have h : (t+1)*b ≤ 2*x := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos v.length)
      omega
    let y := 2*x-(t+1)*b
    have hy : 2^v.length*y=weight (t+1) v+r := by
      unfold y
      rw [Nat.mul_sub]; omega
    rw [Nat.mul_comm (2^v.length) 2,← Nat.mul_assoc] at gap
    obtain ⟨hp,hu,ha⟩ := ih (t:=t+1) (C:=C*2) (by omega) hv hy (by omega)
    have ep : 2*x=(t+1)*b+y := by unfold y; omega
    have eq : 2*x%(t+1)=y := by
      rw [ep,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hx : 0<x ∧ x+C ≤ t+2 := by
      rcases (show b=0 ∨ b=1 by omega) with H|H <;> simp [H] at ep <;> omega
    exact ⟨hx.1,hx.2,by rw [List.length_cons,restart,eq,ha]⟩

theorem decode {v : List Nat} {t r : Nat} (d : Digits v)
    (e : 2^v.length ∣ weight t v+r) (hr : 0<r)
    (gap : r+3*2^v.length ≤ t+v.length+2) :
    ∃ x, 0<x ∧ x<t ∧ run t x v.length=r ∧ 2^v.length*x=weight t v+r := by
  obtain ⟨x,hx⟩ := e
  obtain ⟨p,h,q⟩ := decode_aux (Nat.le_refl 3) d hx.symm hr gap
  exact ⟨x,p,by omega,q,hx.symm⟩

theorem bit_change {t i h : Nat} (hi : i≤h) (ha : 2^i ∣ t+i) :
    2^h ∣ 2^(h-i)*(t+i) := by
  obtain ⟨q,e⟩ := ha
  refine ⟨q,?_⟩
  rw [e,← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel hi]

theorem gap_step {m r : Nat} (hr : r<m) (lo : m+1≤2*r) :
    m+1+2-2*r%(m+1)=2*(m+2-r) := by
  rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt (by omega)]
  omega

theorem last_zero {t h x : Nat} (hu : x<t) (hp : 0<run t x (h+1))
    (ha : 2^(h+1) ∣ t+(h+1)) (ht : 6*2^h≤t) :
    ∃ v y, v.length=h ∧ Digits v ∧ 2*y=run t x (h+1) ∧ 0<y ∧
      y+3*2^h ≤ t+h+2 ∧ 2^h ∣ weight t v+y := by
  obtain ⟨v,hv,hb,e⟩ := encode hu h
  obtain ⟨q,hq⟩ := ha
  have g := division (inside hu h)
  have hm := inside hu (h+1)
  rw [run] at hp hm ⊢
  have eq : t+h+1=2^h*2*q := by rw [Nat.add_assoc,← Nat.pow_succ,hq]
  have he : 2*run t x h=2*(2^h*(q*bit (t+h) (run t x h))) + 2*run t x h%(t+h+1) := by
    rw [← Nat.mul_assoc 2,Nat.mul_comm 2 (2^h),← Nat.mul_assoc,← eq]
    exact g.1
  let y := run t x h - 2^h*(q*bit (t+h) (run t x h))
  have hy : 2*y=2*run t x h%(t+h+1) := by unfold y; omega
  refine ⟨v,y,hv,hb,hy,by omega,by omega,?_⟩
  refine ⟨x-q*bit (t+h) (run t x h),?_⟩
  rw [Nat.mul_sub]
  omega

end PairDebt
