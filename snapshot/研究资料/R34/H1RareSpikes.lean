import H1CarryTemplate

namespace RumorH1.RareSpikes
open RumorH1 RumorH1.SignedTail RumorH1.CarryBounds RumorH1.CarryTemplate

def height (q d : Nat) := max 1 (d-q)
def high (q : Nat) (D : Nat → Nat) (i : Nat) := if q < D i then 1 else 0
def bill (q : Nat) (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => bill q c i n * (1+q*(c (i+n)-1))

theorem pay {q d v x : Nat} (he : 2*v=d+q*x) :
    (if q<v then 2 else 1) * height q v ≤ height q d * (1+q*(x-1)) := by
  have hp : 1 ≤ height q d := by unfold height; omega
  have hh := Nat.mul_le_mul_right (q*(x-1)) hp
  rw [Nat.one_mul] at hh
  rw [Nat.mul_add,Nat.mul_one]
  unfold height at *
  split
  · by_cases hz : x=0
    · rw [hz,Nat.mul_zero] at he; omega
    have hx : q*x=q*(x-1)+q := by rw [← Nat.mul_succ, show (x-1).succ=x by omega]
    omega
  · omega

theorem spent {q c D N} (hc : Carry c q D N) {i} (hi : N ≤ i) (n : Nat) :
    2^(count (high q D) (i+1) n)*height q (D (i+n)) ≤ height q (D i)*bill q c i n := by
  induction n with
  | zero => simp [count,bill]
  | succ n ih =>
    have he := pay (hc (i+n) (by omega)).2
    have hh : 2^(high q D (i+1+n))=(if q < D (i+n+1) then 2 else 1) := by
      rw [show i+1+n=i+n+1 by omega,high]; split <;> rfl
    rw [count,Nat.pow_add,hh,← Nat.add_assoc i n 1,Nat.mul_assoc,bill]
    apply Nat.le_trans (Nat.mul_le_mul_left _ he)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem disagreement {q c D N} (hq : 1 ≤ q) (hc : Carry c q D N) :
    ∃ r e, Template q r e N ∧ ∀ i, N ≤ i → ∀ n,
      count (diff c e) i n + high q D (i+n) ≤
        high q D i + 2*count (high q D) (i+1) n := by
  obtain ⟨r,e,a,ht,ha,hs⟩ := normalize hq hc
  have small : ∀ j, N ≤ j → D j ≤ q → a j=0 := by
    intro j hj hd
    have := (ht j hj).1
    have := hs j hj
    by_cases hz : a j=0
    · exact hz
    have hl := Nat.mul_le_mul_left q (by omega : 1 ≤ a j)
    rw [Nat.mul_one] at hl; omega
  refine ⟨r,e,ht,?_⟩
  intro i hi n
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have he : diff c e (i+n) ≤ high q D (i+n)+high q D (i+n+1) := by
      have h1 := small (i+n) (by omega)
      have h2 := small (i+n+1) (by omega)
      have := ha (i+n) (by omega)
      unfold diff high; split <;> split <;> split <;> omega
    rw [count,count,show i+1+n=i+n+1 by omega,← Nat.add_assoc i n 1]
    omega

end RumorH1.RareSpikes
