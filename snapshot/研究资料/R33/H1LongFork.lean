import H1EndpointChoice

namespace RumorH1.LongFork
open RumorH1 RumorH1.EndpointFork RumorH1.EndpointChoice

private theorem first_steps {t h a} (ha : 4 ≤ a) (ht : t+h+1=2*(2^h*a))
    {j} (hj : j < h) :
    run t (2*a) j = 2*(2^j*a) ∧
    run t (t+2-a) j = t+j+2-2^j*a ∧
    2 < run t (2*a) j ∧ 2 < run t (t+2-a) j := by
  induction j with
  | zero =>
    have h1 : h < 2^h := Nat.lt_two_pow_self
    have h2 := Nat.mul_le_mul_left (2^h) ha
    have h3 := Nat.mul_le_mul_right a (show 1 ≤ 2^h from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at h3
    rw [run,run,Nat.pow_zero,Nat.one_mul]
    omega
  | succ j ih =>
    obtain ⟨hl,hr,_,_⟩ := ih (by omega)
    have hab := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show j+1+1 ≤ h by omega))
    rw [Nat.pow_succ,Nat.pow_succ] at hab
    have h1 : h < 2^h := Nat.lt_two_pow_self
    have h2 := Nat.mul_le_mul_left (2^h) ha
    have h3 := Nat.mul_le_mul_right a (show 1 ≤ 2^j from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at h3
    simp only [Nat.mul_right_comm _ 2 a] at hab
    rw [run,run,hl,hr,Nat.pow_succ,Nat.mul_right_comm (2^j) 2 a,
      Nat.mod_eq_of_lt (by omega : 2*(2*(2^j*a)) < t+j+1),
      Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem two_histories {t h a} (ha : 4 ≤ a) (hh : 1 ≤ h) (ht : t+h+1=2*(2^h*a)) :
    4 ≤ t ∧ 2*a ≤ t ∧ 1 ≤ t+2-a ∧ t+2-a ≤ t ∧
    (∀ j, j < h → 2 < run t (2*a) j ∧ 2 < run t (t+2-a) j) ∧
    run t (2*a) h=1 ∧ 2*run t (t+2-a) h=t+h+3 ∧
    run t (2*a) (h+1)=2 ∧ run t (t+2-a) (h+1)=2 := by
  cases h with
  | zero => omega
  | succ j =>
    obtain ⟨hl,hr,_,_⟩ := first_steps ha ht (by omega : j < j+1)
    have ht' := ht
    rw [Nat.pow_succ,Nat.mul_right_comm (2^j) 2 a] at ht'
    have h1 : j < 2^j := Nat.lt_two_pow_self
    have h2 := Nat.mul_le_mul_left (2^j) ha
    have h3 := Nat.mul_le_mul_right a (show 1 ≤ 2^j from Nat.pow_pos (by decide))
    rw [Nat.one_mul] at h3
    have hu : run t (2*a) (j+1)=1 := by
      rw [run,hl,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    have hm : 2*run t (t+2-a) (j+1)=t+(j+1)+3 := by
      rw [run,hr,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨by omega,by omega,by omega,by omega,fun i hi => (first_steps ha ht hi).2.2,
      hu,hm,?_,?_⟩
    · rw [run,hu,Nat.mod_eq_of_lt (by omega)]
    · rw [run,hm,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega

theorem long_fork {t h a} (ha : 4 ≤ a) (hh : 1 ≤ h) (ht : t+h+1=2*(2^h*a)) :
    Fork t h := by
  obtain ⟨ht4,hl,hp,hr,_,hu,hm,hu',hm'⟩ := two_histories ha hh ht
  have h1 := readings ht4 (by omega) hl hu'
  have h2 := readings ht4 hp hr hm'
  refine ⟨by omega,?_,?_⟩
  · exact (h1.resolve_right (fun h => by have := h.1; omega)).2
  · exact (h2.resolve_left (fun h => by have := h.1; omega)).2

end RumorH1.LongFork
