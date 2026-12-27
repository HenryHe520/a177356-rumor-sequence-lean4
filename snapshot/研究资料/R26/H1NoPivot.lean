import H1SharpJoint
import H1Periodic
import H1Joint

namespace RumorH1.NoPivot
open RumorH1 RumorH1.Periodic RumorH1.Eight

private theorem grows {i : Nat} (hi : 9 ≤ i) : 361+i < 2^i := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : i=8
    · subst i; decide
    have ha := ih (by omega)
    rw [Nat.pow_succ]; omega

private theorem tiny {i : Nat} (hi : 1 ≤ i) (hl : i < 9) : ¬ 2^i ∣ 360+i := by
  have h : i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases h with h|h|h|h|h|h|h|h <;> subst i <;> decide

/-- At these layers even an integral single switch is impossible at any time. -/
theorem no_single {t : Nat} (ht : 15 ≤ t) (i : Nat) (hi : 1 ≤ i) :
    ¬ 2^i ∣ 2^t+360+i := by
  intro hd
  by_cases h : i ≤ t
  · rw [Nat.add_assoc] at hd
    have h' := (Nat.dvd_add_iff_right (Nat.pow_dvd_pow 2 h)).mpr hd
    by_cases hl : i < 9
    · exact tiny hi hl h'
    · have hm := grows (i := i) (by omega)
      have he := Nat.le_of_dvd (by omega) h'
      omega
  · have hh := grows (i := i-1) (by omega)
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ i-1 by omega)
    have he := Nat.le_of_dvd (show 0 < 2^t+360+i by have hp := Nat.two_pow_pos t; omega) hd
    have eq : 2^i = 2^(i-1)*2 := by rw [← Nat.pow_succ,show (i-1).succ=i by omega]
    omega

/-- The exact first whole-layer merger horizon is 14 on an unbounded family
with no individual alignment. A specific trajectory needs eight bit changes. -/
theorem exact_fourteen {t : Nat} (ht : 15 ≤ t) :
    let n := 2^t+360
    (∀ i, 1 ≤ i → ¬ 2^i ∣ n+i) ∧
    MLe n 14 ∧ (∀ k < 14, ¬MLe n k) ∧
    ∃ x, x < n ∧ x%2=1 ∧
      (∃ y, y < n ∧ y%2=0 ∧ run n x 14 = run n y 14) ∧
      ∀ y, y < n → y%2=0 → run n x 14 = run n y 14 →
        distance (code n x 14) (code n y 14) = 8 := by
  intro n
  have hm : 32768 ∣ 2^t := Nat.pow_dvd_pow 2 ht
  have hpow := Nat.le_of_dvd (Nat.two_pow_pos t) hm
  have hn : 33128 ≤ n := by unfold n; omega
  have hc : n%32768=360 := by unfold n; omega
  obtain ⟨x,hx,hxo,_,_,hw,hs⟩ := sharp hn hc
  refine ⟨no_single ht, family14 (by omega) (Or.inl (by omega)), ?_,
    x,hx,hxo,hw,fun y hy he hv => (hs y hy he hv).1⟩
  intro k hk h
  obtain ⟨y,hy,he,hv⟩ :=
    ((Aset_eq_Eset_iff_MLe n k).mpr h (run n x k)).mp ⟨x,by omega,rfl⟩
  have hh := tail_eq _ _ _ _ hv.symm (14-k)
  rw [show k+(14-k)=14 by omega] at hh
  exact (hs y hy he hh).2 k hk hv.symm

end RumorH1.NoPivot
#print axioms RumorH1.NoPivot.no_single
#print axioms RumorH1.NoPivot.exact_fourteen
