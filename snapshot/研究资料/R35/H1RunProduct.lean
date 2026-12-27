import H1ContactSieve

namespace RumorH1.RunProduct
open RumorH1.SpikeBudget

/-- true records a mirror, false a unit. The initial x mirrors precede the word. -/
def prod (x : Nat) : List Bool → Nat
  | [] => fee x
  | true :: w => prod (x+1) w
  | false :: w => fee x * prod 0 w

theorem bridge (x y : Nat) : fee (x+1+y) ≤ 3 * (fee x * fee y) := by
  have ha : 1 ≤ fee x := by unfold fee; omega
  have hb : 1 ≤ fee y := by unfold fee; omega
  have h := Nat.mul_le_mul_right (fee y) ha
  have g := Nat.mul_le_mul_left (fee x) hb
  rw [Nat.one_mul] at h
  rw [Nat.mul_one] at g
  unfold fee at *; omega

theorem merge (x y : Nat) (w : List Bool) :
    prod (x+1+y) w ≤ 3 * (fee x * prod y w) := by
  induction w generalizing y with
  | nil => exact bridge x y
  | cons b w ih =>
    cases b with
    | true => exact ih (y+1)
    | false =>
      simp only [prod,← Nat.mul_assoc]
      have he := bridge x y
      rw [← Nat.mul_assoc] at he
      exact Nat.mul_le_mul_right _ he

/-- Erase mirrors whose orientation cannot be certified. -/
inductive Thin : List Bool → List Bool → Nat → Prop where
  | nil : Thin [] [] 0
  | keep {u v n} (b : Bool) (h : Thin u v n) : Thin (b::u) (b::v) n
  | erase {u v n} (h : Thin u v n) : Thin (true::u) (false::v) (n+1)

theorem upper {u v n} (h : Thin u v n) (x : Nat) : prod x u ≤ 3^n * prod x v := by
  induction h generalizing x with
  | nil => simp [prod]
  | keep b h ih =>
    cases b with
    | true => exact ih (x+1)
    | false =>
      simp only [prod]
      rw [Nat.mul_left_comm (3^_)]
      exact Nat.mul_le_mul_left _ (ih 0)
  | @erase u v n h ih =>
    rw [prod,prod,Nat.pow_succ,Nat.mul_assoc]
    apply Nat.le_trans (ih (x+1))
    exact Nat.mul_le_mul_left _ (merge x 0 v)

def word (c : Nat → Nat) (i : Nat) : Nat → List Bool
  | 0 => []
  | n+1 => false :: (List.replicate (c i) true ++ word c (i+1) n)

theorem copies (x j : Nat) (w : List Bool) :
    prod x (List.replicate j true ++ w)=prod (x+j) w := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ,List.cons_append,prod,ih,show x+1+j=x+(j+1) by omega]

theorem read (c : Nat → Nat) (i n x : Nat) :
    prod x (word c i n) = fee x * cost c i n := by
  induction n generalizing i x with
  | zero => simp [word,prod,cost]
  | succ n ih =>
    rw [word,prod,copies,Nat.zero_add,ih,Nat.add_comm n 1,mul_cost c i 1 n]
    simp [cost]

theorem sieve {c i n v a} (h : Thin (word c i n) v a) :
    cost c i n ≤ 3^a * prod 0 v := by
  have hu := upper h 0
  rwa [read,show fee 0 = 1 by rfl,Nat.one_mul] at hu

end RumorH1.RunProduct
