import Std

/- A binary tree of standard coefficients, with the even exponents in the
   left subtree and the odd exponents in the right subtree. The Boolean flag
   is the coefficient reduced mod 2, after removing a common power of 2.
   The natural mass is an independent majorant of the support. -/
namespace BalancedSupport

inductive Tree where
  | leaf (marked : Bool) (mass : Nat)
  | node (left right : Tree)

open Tree

def total : Tree → Nat
  | leaf _ m => m
  | node a b => total a + total b

def valid : Tree → List Bool → Prop
  | leaf c m, [] => c = true → 1 ≤ m
  | node l r, b::ds =>
      valid l ds ∧ valid r ds ∧ (b = true → total l = total r)
  | _,_ => False

/- Coefficient at i in P(1+T) modulo 2. In characteristic 2 the children
   contribute E(1+T^2) + (1+T) O(1+T^2). -/
def coeff : Tree → Nat → Bool
  | leaf c _, j => if j = 0 then c else false
  | node a b, j =>
      if j%2 = 0 then xor (coeff a (j/2)) (coeff b (j/2))
      else coeff b (j/2)

def First (a : Tree) (j : Nat) : Prop :=
  coeff a j = true ∧ ∀ i < j, coeff a i = false

/- Count the levels present in the union of the mask and the binary digits
   of j, from the low end. -/
def covered : List Bool → Nat → Nat
  | [],_ => 0
  | b::ds,j => covered ds (j/2) + if b = true ∨ j%2=1 then 1 else 0

theorem even_coeff (a b : Tree) (j : Nat) :
    coeff (node a b) (2*j) = xor (coeff a j) (coeff b j) := by
  rw [coeff, if_pos (by omega), show 2*j/2 = j by omega]

theorem odd_coeff (a b : Tree) (j : Nat) :
    coeff (node a b) (2*j+1) = coeff b j := by
  rw [coeff, if_neg (by omega), show (2*j+1)/2 = j by omega]

theorem xor_zero {a b : Bool} (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem xor_one {a b : Bool} (h : xor a b = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

theorem lower_vanish {a b : Tree} {j : Nat} (h : First (node a b) j) :
    (∀ l < j/2, coeff a l = false) ∧ (∀ l < j/2, coeff b l = false) := by
  have right : ∀ l < j/2, coeff b l = false := by
    intro l hl
    rw [← odd_coeff a b l]
    exact h.2 _ (by omega)
  refine ⟨?_,right⟩
  intro l hl
  have ee := h.2 (2*l) (by omega)
  rw [even_coeff] at ee
  exact (xor_zero ee).trans (right l hl)

theorem even_first {a b : Tree} {j : Nat} (h : First (node a b) j)
    (hj : j%2=0) : First a (j/2) ∨ First b (j/2) := by
  have e := h.1
  rw [coeff,if_pos hj] at e
  obtain ⟨l,r⟩ := lower_vanish h
  rcases xor_one e with ha | hb
  · exact .inl ⟨ha,l⟩
  · exact .inr ⟨hb,r⟩

theorem odd_first {a b : Tree} {j : Nat} (h : First (node a b) j)
    (hj : j%2=1) : First a (j/2) ∧ First b (j/2) := by
  have e := h.1
  rw [coeff,if_neg (by omega)] at e
  have e0 := h.2 (2*(j/2)) (by omega)
  rw [even_coeff] at e0
  obtain ⟨l,r⟩ := lower_vanish h
  exact ⟨⟨(xor_zero e0).trans e,l⟩,⟨e,r⟩⟩

theorem first_range {a : Tree} {d : List Bool} {j : Nat}
    (v : valid a d) (h : First a j) : j < 2^d.length := by
  induction d generalizing a j with
  | nil =>
    cases a with
    | leaf c m =>
      have e := h.1
      simp only [coeff] at e
      split at e <;> simp_all
    | node l r => simp [valid] at v
  | cons b ds ih =>
    cases a with
    | leaf c m => simp [valid] at v
    | node l r =>
      obtain ⟨vl,vr,_⟩ := v
      rw [List.length_cons, Nat.pow_succ]
      by_cases hj : j%2=0
      · rcases even_first h hj with left | right
        · have := ih vl left
          omega
        · have := ih vr right
          omega
      · have := ih vl (odd_first h (by omega)).1
        omega

theorem support_with_balance {a : Tree} {d : List Bool} {j : Nat}
    (v : valid a d) (h : First a j) : 2^covered d j ≤ total a := by
  induction d generalizing a j with
  | nil =>
    cases a with
    | leaf c m =>
      have e := h.1
      simp only [coeff] at e
      split at e
      · simpa [total,covered] using v e
      · contradiction
    | node l r => simp [valid] at v
  | cons b ds ih =>
    cases a with
    | leaf c m => simp [valid] at v
    | node l r =>
      obtain ⟨vl,vr,eq⟩ := v
      rw [total, covered]
      by_cases hj : j%2=0
      · have he := even_first h hj
        cases b with
        | false =>
          rw [if_neg (by simp [hj]),Nat.add_zero]
          rcases he with left | right
          · exact Nat.le_add_right_of_le (ih vl left)
          · exact Nat.le_add_left_of_le (ih vr right)
        | true =>
          rw [if_pos (Or.inl rfl),Nat.pow_succ]
          have hh := eq rfl
          rcases he with left | right
          · have := ih vl left
            omega
          · have := ih vr right
            omega
      · have ho : j%2 = 1 := by omega
        rw [if_pos (Or.inr ho),Nat.pow_succ]
        obtain ⟨al,ar⟩ := odd_first h ho
        have lbound := ih vl al
        have rbound := ih vr ar
        omega

end BalancedSupport

#print axioms BalancedSupport.even_coeff
#print axioms BalancedSupport.odd_coeff
#print axioms BalancedSupport.xor_zero
#print axioms BalancedSupport.xor_one
#print axioms BalancedSupport.lower_vanish
#print axioms BalancedSupport.even_first
#print axioms BalancedSupport.odd_first
#print axioms BalancedSupport.first_range
#print axioms BalancedSupport.support_with_balance
