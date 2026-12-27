import Std

/- Positive integer paths through the closed-tail expansion tree.
   Absolute layer numbers start at t. No facts about infinite series used. -/
namespace TwoEnds

def Step (n x y : Nat) : Prop := y = 2*x ∨ y+n = 2*x

def Interior (t : Nat) (v : Nat → Nat) : Prop :=
  ∀ m, t ≤ m → 0 < v m ∧ v m ≤ m+1 ∧ Step (m+1) (v m) (v (m+1))

def Hit (c : Nat) : Prop :=
  ∀ (t : Nat) (v : Nat → Nat), 0 < v t → v t ≤ t →
    (∀ m, t ≤ m → v (m+1) = (2*v m)%(m+1)) →
    ∃ m, t ≤ m ∧ v m ≤ c

def Visits (c : Nat) : Prop :=
  ∀ (t : Nat) (v : Nat → Nat), Interior t v →
    ∀ L, ∃ m, t ≤ m ∧ L ≤ m ∧ (m ≤ v m ∨ v m ≤ c)

theorem mod_step {n x : Nat} (h : x < n) : Step n x ((2*x)%n) := by
  unfold Step
  by_cases h₁ : 2*x < n
  · exact Or.inl (Nat.mod_eq_of_lt h₁)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : n ≤ 2*x), Nat.mod_eq_of_lt (by omega : 2*x-n < n)]
    omega

theorem inside_greedy {n x y : Nat} (s : Step n x y) (hy : y < n) :
    y = (2*x)%n := by
  rcases s with h|h
  · rw [Nat.mod_eq_of_lt (show 2*x < n by omega)]
    exact h
  · rw [← h, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

theorem hit_iff_visits (c : Nat) : Hit c ↔ Visits c := by
  constructor
  · intro good t v hi L
    apply Classical.byContradiction
    intro miss
    have away (m : Nat) (hm : max t L ≤ m) : v m < m ∧ c < v m := by
      have : ¬(m ≤ v m ∨ v m ≤ c) := fun h => miss ⟨m,by omega,by omega,h⟩
      omega
    have start := away (max t L) (Nat.le_refl _)
    have step (m : Nat) (hm : max t L ≤ m) : v (m+1) = (2*v m)%(m+1) :=
      inside_greedy (hi m (by omega)).2.2 (away (m+1) (by omega)).1
    obtain ⟨m,hm,hc⟩ := good (max t L) v (by omega) (by omega) step
    exact Nat.not_le_of_lt (away m hm).2 hc
  · intro visits t v _ _ step
    apply Classical.byContradiction
    intro miss
    have large (m : Nat) (hm : t ≤ m) : c < v m :=
      Nat.lt_of_not_ge (fun h => miss ⟨m,hm,h⟩)
    have strict (m : Nat) (hm : t+1 ≤ m) : v m < m := by
      cases m with
      | zero => omega
      | succ j =>
        rw [step j (by omega)]
        exact Nat.mod_lt _ (by omega)
    have interior : Interior (t+1) v := by
      intro m hm
      have a := strict m hm
      have b := large m (by omega)
      refine ⟨by omega, by omega, ?_⟩
      rw [step m (by omega)]
      exact mod_step (by omega)
    obtain ⟨m,hm,_,h⟩ := visits _ _ interior 0
    have := strict m hm
    have := large m (by omega)
    omega

theorem complement {t : Nat} {v : Nat → Nat} (h : Interior t v) :
    Interior t (fun m => m+2-v m) := by
  intro m hm
  obtain ⟨hp,hb,hs⟩ := h m hm
  obtain ⟨hq,hc,_⟩ := h (m+1) (by omega)
  unfold Step at *
  dsimp
  omega

theorem folded {t : Nat} {v : Nat → Nat} (h : Interior t v) (m : Nat) (hm : t ≤ m) :
    let d := min (v m) (m+2-v m)
    min (v (m+1)) (m+3-v (m+1)) = min (2*d) (m+3-2*d) := by
  obtain ⟨hp,hb,hs⟩ := h m hm
  obtain ⟨hq,hc,_⟩ := h (m+1) (by omega)
  unfold Step at hs
  dsimp
  omega

theorem two_interior {m x : Nat} :
    (0 < 2*x ∧ 2*x ≤ m+1 ∧ 0 < 2*x-m ∧ 2*x-m ≤ m+1) ↔ 2*x = m+1 := by
  omega

theorem two_closed {m x : Nat} :
    (2*x ≤ m+2 ∧ m ≤ 2*x ∧ 2*x-m ≤ m+2) ↔
    (2*x=m ∨ 2*x=m+1 ∨ 2*x=m+2) := by
  omega

theorem h1 : Hit 0 ↔ Visits 0 := hit_iff_visits 0
theorem small : Hit 2 ↔ Visits 2 := hit_iff_visits 2

/- Integer-scaled sign test for the torus calculation. D is a common
   scale, U the fractional coordinate times D, E the signed error times D.
   No rounding or floating-point comparisons are needed. -/
def SignCorrect (D U E : Int) : Prop :=
  (0 < 2*U ∧ 2*U < D ∧ -D < 2*E ∧ 2*E < 0) ∨
  (D < 2*U ∧ U < D ∧ 0 < 2*E ∧ 2*E < D)

theorem no_wrap {D U E V F b : Int} (s : SignCorrect D U E)
    (s' : SignCorrect D V F) (h : V = 2*U-b*D) (hb : b = 0 ∨ b = 1) :
    -D < 2*E+2*U-F-2*(b*D) ∧ 2*E+2*U-F-2*(b*D) < D := by
  unfold SignCorrect at s s'
  rcases hb with rfl|rfl <;> simp only [Int.zero_mul, Int.one_mul] at * <;> omega

theorem only_zero {D a : Int} (hD : 0 < D) (l : -D < a*D) (r : a*D < D) :
    a = 0 := by
  have low : 0 ≤ a := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_le_mul_of_nonneg_right (show a ≤ -1 by omega) (show 0 ≤ D by omega)
    rw [Int.neg_one_mul] at this
    omega
  have high : a ≤ 0 := by
    apply Int.le_of_not_gt
    intro h
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ D by omega)
    rw [Int.one_mul] at this
    omega
  omega

theorem sign_recurrence {D U E V F b m x y : Int} (hD : 0 < D)
    (s : SignCorrect D U E) (s' : SignCorrect D V F)
    (h : V = 2*U-b*D) (hb : b = 0 ∨ b = 1)
    (hx : x*D = (m+2)*U-E) (hy : y*D = (m+3)*V-F) :
    y+(m+1)*b = 2*x := by
  obtain ⟨l,r⟩ := no_wrap s s' h hb
  have eq : (y+(m+1)*b-2*x)*D = 2*E+2*U-F-2*(b*D) := by
    rw [Int.sub_mul, Int.add_mul, Int.mul_assoc (m+1) b D, Int.mul_assoc 2 x D, hy, hx, h]
    simp only [Int.add_mul, Int.mul_sub, Int.one_mul]
    rw [Int.mul_left_comm m 2 U]
    omega
  rw [← eq] at l r
  exact Int.sub_eq_zero.mp (only_zero hD l r)

end TwoEnds

#print axioms TwoEnds.mod_step
#print axioms TwoEnds.inside_greedy
#print axioms TwoEnds.hit_iff_visits
#print axioms TwoEnds.complement
#print axioms TwoEnds.folded
#print axioms TwoEnds.two_interior
#print axioms TwoEnds.two_closed
#print axioms TwoEnds.h1
#print axioms TwoEnds.small
#print axioms TwoEnds.no_wrap
#print axioms TwoEnds.only_zero
#print axioms TwoEnds.sign_recurrence
