import H1Core

/-!
A restriction of H1 to the 001 branch of the running-modulus recurrence.
Compile H1Core.lean to H1Core.olean first. Only definitions and restart
from that file are used. This is an equivalence, not a proof of termination.
-/
namespace RumorH1.Window

def Bad (t x : Nat) : Prop := 0 < x ∧ x ≤ t ∧ ¬ Dies t x

theorem forward {t x : Nat} (h : Bad t x) :
    Bad (t+1) (2*x % (t+1)) := by
  have hn : ¬ Dies (t+1) (2*x % (t+1)) := by
    rintro ⟨i,hi⟩
    exact h.2.2 ⟨i+1, (restart t x i).trans hi⟩
  refine ⟨?_, Nat.le_of_lt (Nat.mod_lt _ (by omega)), hn⟩
  apply Classical.byContradiction
  intro hz
  exact hn ⟨0, show 2*x % (t+1) = 0 by omega⟩

theorem step_cases {t x : Nat} (h : Bad t x) :
    (2*x < t+1 ∧ Bad (t+1) (2*x)) ∨
    (t+1 < 2*x ∧ Bad (t+1) (2*x-(t+1))) := by
  have f := forward h
  have hx := h.2.1
  by_cases a : 2*x < t+1
  · rw [Nat.mod_eq_of_lt a] at f
    exact .inl ⟨a,f⟩
  · rw [Nat.mod_eq_sub_mod (by omega : t+1 ≤ 2*x),
        Nat.mod_eq_of_lt (by omega : 2*x-(t+1) < t+1)] at f
    have := f.1
    exact .inr ⟨by omega,f⟩

/-- The next three quotients are 0, 0, 1. The final remainder can be zero. -/
def Narrow (K : Nat) : Prop :=
  ∀ t x : Nat, K ≤ t → 0 < x → x ≤ t →
    4*x < t+2 → t+3 ≤ 8*x → Dies t x

variable {K : Nat}

/-- Repeated doubling decreases the positive gap t+2-4*x. -/
theorem lower (H : Narrow K) {t x : Nat} (ht : K ≤ t) (b : Bad t x) :
    t+2 ≤ 4*x := by
  have aux : ∀ r t x : Nat, K ≤ t → Bad t x → t+2 ≤ 4*x+r → t+2 ≤ 4*x := by
    intro r
    induction r with
    | zero => intros; omega
    | succ r ih =>
      intro u v hu hv hgap
      have hp := hv.1
      apply Classical.byContradiction
      intro hlow
      by_cases hw : u+3 ≤ 8*v
      · exact hv.2.2 (H u v hu hp hv.2.1 (by omega) hw)
      · rcases step_cases hv with h | h
        · have hh := ih (u+1) (2*v) (by omega) h.2 (by omega)
          omega
        · omega
  exact aux (t+2) t x ht b (by omega)

/-- Under the window hypothesis a bad tail stays away from 1 and 2.
Reflection is therefore legal at every later layer. -/
theorem mirror (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) : Bad t (t+2-x) := by
  have aux : ∀ k t x : Nat, K ≤ t → 12 ≤ t → Bad t x → run t (t+2-x) k ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro u v hu hu' hv
      have := hv.2.1
      change u+2-v ≠ 0
      omega
    | succ k ih =>
      intro u v hu hu' hv
      have hl := lower H hu hv
      have hm := hv.2.1
      rw [restart]
      rcases step_cases hv with h | h
      · have hn := lower H (by omega : K ≤ u+1) h.2
        rw [Nat.mod_eq_sub_mod (by omega : u+1 ≤ 2*(u+2-v)),
            Nat.mod_eq_of_lt (by omega : 2*(u+2-v)-(u+1) < u+1),
            show 2*(u+2-v)-(u+1) = u+1+2-2*v by omega]
        exact ih (u+1) (2*v) (by omega) (by omega) h.2
      · have hn := lower H (by omega : K ≤ u+1) h.2
        rw [Nat.mod_eq_of_lt (by omega : 2*(u+2-v) < u+1),
            show 2*(u+2-v) = u+1+2-(2*v-(u+1)) by omega]
        exact ih (u+1) (2*v-(u+1)) (by omega) (by omega) h.2
  have := b.2.1
  have hl := lower H ht b
  exact ⟨by omega, by omega, fun ⟨k,hk⟩ => aux k t x ht ht' b hk⟩

theorem upper (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) : 4*x ≤ 3*t+6 := by
  have := lower H ht (mirror H ht ht' b)
  omega

theorem high_low (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) (hi : t+1 < 2*x) :
    2*(2*x-(t+1)) < t+2 := by
  have hu := upper H ht ht' b
  rcases step_cases b with h | h
  · omega
  · rcases step_cases h.2 with g | g
    · exact g.1
    · have := lower H (by omega : K ≤ t+1+1) g.2
      omega

theorem two (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) (lo : 2*x < t+1) :
    ∃ z, Bad (t+2) z ∧ 2*z < t+3 ∧ z+(t+2) = 4*x := by
  have hl := lower H ht b
  rcases step_cases b with h | h
  · rcases step_cases h.2 with g | g
    · omega
    · exact ⟨_,g.2,high_low H (by omega) (by omega) h.2 g.1,by omega⟩
  · omega

/-- On an alternating tail the nonzero integer 9*x-3*t-8 scales by 4
in two steps. Even a linear lower estimate followed by one extra pair
contradicts the allowed interval. -/
theorem no_low (H : Narrow K) {t x : Nat} (ht : K ≤ t) (ht' : 12 ≤ t)
    (b : Bad t x) (lo : 2*x < t+1) : False := by
  have grow : ∀ k : Nat, ∃ z, Bad (t+2*k) z ∧ 2*z < t+2*k+1 ∧
      (9*z ≥ 3*(t+2*k)+8+(1+3*k) ∨ 9*z+(1+3*k) ≤ 3*(t+2*k)+8) := by
    intro k
    induction k with
    | zero => exact ⟨x,b,lo,by omega⟩
    | succ k ih =>
      obtain ⟨v,hv,hl,he⟩ := ih
      obtain ⟨z,hz,hlo,heq⟩ := two H (by omega) (by omega) hv hl
      rw [show t+2*(k+1) = t+2*k+2 by omega]
      exact ⟨z,hz,hlo,by omega⟩
  obtain ⟨v,hv,hl,he⟩ := grow (t+10)
  obtain ⟨z,hz,hlo,heq⟩ := two H (by omega) (by omega) hv hl
  omega

/-- The cutoff is arbitrary. No separate finite base is assumed. -/
theorem h1_iff_narrow (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ Narrow K := by
  constructor
  · exact fun h t x _ hx hxt _ _ => h t x hx hxt
  intro H t x hx hxt
  apply Classical.byContradiction
  intro hn
  have reach : ∀ k : Nat, ∃ y, Bad (t+k) y := by
    intro k
    induction k with
    | zero => exact ⟨x,hx,hxt,hn⟩
    | succ k ih =>
      obtain ⟨v,hv⟩ := ih
      exact ⟨_,forward hv⟩
  obtain ⟨v,hv⟩ := reach (K+12)
  rcases step_cases hv with h | h
  · exact no_low H (by omega) (by omega) hv h.1
  · exact no_low H (by omega) (by omega) h.2
      (high_low H (by omega) (by omega) hv h.1)

end RumorH1.Window
