import H1RareSpikes

namespace RumorH1.PeriodicDigits
open RumorH1 RumorH1.CarryTemplate RumorH1.CarryBounds RumorH1.SignedTail

theorem telescope {q r e N} (ht : Template q r e N) {i} (hi : N ≤ i) (k : Nat) :
    2^k*r (i+k) = r i + q*mass (fun j => e (i+j)) k := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,← Nat.add_assoc i k 1,(ht (i+k) (by omega)).2.2.2,
      Nat.mul_add,ih,mass,Nat.mul_add q,Nat.mul_left_comm q (2^k),Nat.add_assoc]

private theorem unique_rep {q a b m n : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hua : a ≤ q) (hub : b ≤ q) (he : a+q*m=b+q*n) : a=b := by
  rcases Nat.lt_trichotomy m n with h|h|h
  · have := Nat.mul_le_mul_left q (by omega : m+1 ≤ n)
    rw [Nat.mul_succ] at this; omega
  · subst n; omega
  · have := Nat.mul_le_mul_left q (by omega : n+1 ≤ m)
    rw [Nat.mul_succ] at this; omega

theorem state_period {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k-1)
    {i} (hi : N ≤ i) : r (i+k)=r i := by
  obtain ⟨m,hm⟩ := hp
  have h := telescope ht hi k
  have : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  rw [show 2^k=1+q*m by omega,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at h
  exact unique_rep (ht _ (by omega)).1 (ht _ hi).1 (ht _ (by omega)).2.1 (ht _ hi).2.1 h

theorem period {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k-1)
    {i} (hi : N ≤ i) : e (i+k)=e i := by
  have h := (ht (i+k) (by omega)).2.2.2
  rw [show i+k+1=i+1+k by omega,state_period ht hp (by omega : N ≤ i+1),
      state_period ht hp hi,(ht i hi).2.2.2] at h
  have := ht i hi
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by omega)

theorem complement_state {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k+1)
    {i} (hi : N ≤ i) (hs : r i < q) : r (i+k)+r i=q := by
  obtain ⟨m,hm⟩ := hp
  have h := telescope ht hi k
  have hh := congrArg (fun b => b*r (i+k)) hm
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hh
  rw [h] at hh
  let b := mass (fun j => e (i+j)) k
  change r i+q*b+r (i+k)=q*(m*r (i+k)) at hh
  have h1 := ht i hi
  have h2 := ht (i+k) (by omega)
  have hle : b+1 ≤ m*r (i+k) := by
    apply Classical.byContradiction; intro hn
    have := Nat.mul_le_mul_left q (by omega : m*r (i+k) ≤ b)
    omega
  have he : m*r (i+k) ≤ b+1 := by
    apply Classical.byContradiction; intro hn
    have := Nat.mul_le_mul_left q (by omega : b+2 ≤ m*r (i+k))
    rw [Nat.mul_add] at this; omega
  rw [show m*r (i+k)=b+1 by omega,Nat.mul_succ] at hh
  omega

theorem complement {q r e N k} (ht : Template q r e N) (hp : q ∣ 2^k+1)
    (hs : ∀ j, N ≤ j → r j < q) {i} (hi : N ≤ i) : e i+e (i+k)=1 := by
  have h1 := complement_state ht hp hi (hs i hi)
  have h2 := complement_state ht hp (by omega : N ≤ i+1) (hs _ (by omega))
  rw [show i+1+k=i+k+1 by omega] at h2
  have h3 := (ht i hi).2.2.2
  have h4 := (ht (i+k) (by omega)).2.2.2
  have := ht i hi
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
  rw [Nat.mul_add,Nat.mul_one]; omega

end RumorH1.PeriodicDigits
