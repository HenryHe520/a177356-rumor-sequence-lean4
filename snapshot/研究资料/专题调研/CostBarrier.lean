import Std
namespace CantorSurvey

/-- An exact replacement of the residual 2^(-j), with repetitions
    represented by repeated indices. H sets a common denominator 2^(H+1). -/
def Tail (j : Nat) (ks : List Nat) : Prop :=
  ∃ H, j ≤ H ∧ (∀ k ∈ ks, j < k ∧ k ≤ H) ∧
    (ks.map (fun k => (k+2)*2^(H-k))).sum = (2:Nat)^(H+1-j)

theorem one {k j} (h : Tail j [k]) : k+2=2^(k+1-j) := by
  obtain ⟨H,hj,hk,he⟩ := h
  have := hk k (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at he
  rw [show H+1-j=k+1-j+(H-k) by omega,Nat.pow_add] at he
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) he

theorem not_single_three (k : Nat) : ¬ Tail 3 [k] := by
  intro h
  have he := one h
  obtain ⟨H,_,hu,_⟩ := h
  have := hu k (by simp)
  by_cases hk : k=4
  · subst k; contradiction
  have up : ∀ n : Nat, n+5+2 < 2^(n+3) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show n+1+3=n+3+1 by omega,Nat.pow_succ]; omega
  have hx := up (k-5)
  rw [show k-5+3=k+1-3 by omega] at hx
  omega

theorem earliest_min (g : Nat → Nat) (i : Nat) :
    ∃ j, i ≤ j ∧ (∀ k, i ≤ k → g j ≤ g k) ∧ (j=i ∨ g j < g (j-1)) := by
  suffices ∀ b : Nat, (∃ k, i ≤ k ∧ g k=b) →
      ∃ j, i ≤ j ∧ (∀ k, i ≤ k → g j ≤ g k) ∧ (j=i ∨ g j < g (j-1)) from
    this (g i) ⟨i,by omega,rfl⟩
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro h
    by_cases hl : ∃ k, i ≤ k ∧ g k < b
    · obtain ⟨k,hk,hg⟩ := hl
      exact ih _ hg ⟨k,hk,rfl⟩
    have min : ∀ k, i ≤ k → b ≤ g k := by
      intro k hk
      exact Nat.le_of_not_gt (fun hp => hl ⟨k,hk,hp⟩)
    obtain ⟨k,hk,hb⟩ := h
    induction k with
    | zero => exact ⟨0,hk,by rw [hb]; exact min, .inl (by omega)⟩
    | succ k hrec =>
      by_cases eq : k+1=i
      · exact ⟨k+1,hk,by rw [hb]; exact min,.inl eq⟩
      have h0 := min k (by omega)
      by_cases hg : g k=b
      · exact hrec (by omega) hg
      exact ⟨k+1,hk,by rw [hb]; exact min,.inr (by simp; omega)⟩

/-- Even for the input 2 at a single digit, the forced carry to j-1
    plus a finite positive tail cannot always respect a positive integer budget. -/
theorem impossible (g : Nat → Nat) (pos : ∀ j, 1 ≤ g j)
    (rule : ∀ j, 3 ≤ j → ∃ ks, Tail j ks ∧
        g (j-1)+(ks.map g).sum ≤ 2*g j) : False := by
  obtain ⟨j,hj,hmin,hprev⟩ := earliest_min g 3
  obtain ⟨ks,h,le⟩ := rule j hj
  have h0 : ks ≠ [] := by
    intro hem
    subst ks
    obtain ⟨H,_,_,he⟩ := h
    have hp : 0 < (2:Nat)^(H+1-j) := Nat.pow_pos (by decide)
    simp at he
    omega
  cases ks with
  | nil => contradiction
  | cons k ks =>
    have hb : ∀ x ∈ k::ks, g j ≤ g x := by
      obtain ⟨_,_,hi,_⟩ := h
      intro x hx
      have := hi x hx
      exact hmin x (by omega)
    have := hb k (by simp)
    simp only [List.map_cons,List.sum_cons] at le
    rcases hprev with h3|hlt
    · subst j
      cases ks with
      | nil => exact not_single_three k h
      | cons l ls =>
        have := hb l (by simp)
        have := pos (3-1)
        simp only [List.map_cons,List.sum_cons] at le
        omega
    · omega

#print axioms impossible
end CantorSurvey
