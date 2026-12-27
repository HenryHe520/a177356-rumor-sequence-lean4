import H1SignedTail

namespace RumorH1.CarryBounds
open RumorH1.SignedTail RumorH1.RecordChain

def count (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count c i n + c (i+n)

def HasRatio (u q : Nat) : Prop := ∃ a b, Ratio u q a b

theorem ratio_carry {s q} (hr : Rows s) (hm : Often s) (hq : 1 ≤ q) :
    HasRatio (s 0) q ↔ ∃ N D, Carry (digit s) q D N := by
  constructor
  · rintro ⟨a,b,h⟩
    obtain ⟨n,d,hd,_⟩ := carry_of_ratio (frequent_of_often hm) hq
      ((ratio_iff hr q a b).mp h)
    exact ⟨n,d,hd⟩
  · rintro ⟨n,d,hd⟩
    exact ⟨_,_,(ratio_iff hr _ _ _).mpr (carry_suffices hd)⟩

private theorem exp_bound {q L : Nat} (hl : 1+q ≤ 2^L) (m : Nat) :
    1+q*m ≤ 2^(L*m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.mul_le_mul ih hl
    rw [← Nat.pow_add] at h
    rw [Nat.mul_succ L,Nat.mul_succ q]
    rw [Nat.mul_add,Nat.mul_one] at h
    have hq := Nat.mul_le_mul_right q (show 1 ≤ 1+q*m by omega)
    rw [Nat.one_mul] at hq
    omega

theorem exponential {c q D N L} (hc : Carry c q D N) (hl : 1+q ≤ 2^L)
    {i} (hi : N ≤ i) (n : Nat) :
    2^n * D (i+n) ≤ D i * 2^(L * count c i n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    obtain ⟨hp,he⟩ := hc (i+n) (by omega)
    have hm := Nat.mul_le_mul_left (D (i+n)) (exp_bound hl (c (i+n)))
    have hq := Nat.mul_le_mul_right (q*c (i+n)) hp
    rw [Nat.one_mul] at hq
    rw [Nat.mul_add,Nat.mul_one] at hm
    have hh : 2*D (i+n+1) ≤ D (i+n)*2^(L*c (i+n)) := by omega
    rw [Nat.pow_succ,Nat.mul_assoc,← Nat.add_assoc,count,Nat.mul_add,Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul_left _ hh)
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

theorem density {c q D N L} (hc : Carry c q D N) (hl : 1+q ≤ 2^L)
    {i b} (hi : N ≤ i) (hb : D i ≤ 2^b) (n : Nat) :
    n ≤ b + L * count c i n := by
  have h := exponential hc hl hi n
  have h1 := Nat.mul_le_mul_left (2^n) (hc (i+n) (by omega)).1
  rw [Nat.mul_one] at h1
  have h2 := Nat.mul_le_mul_right (2^(L*count c i n)) hb
  rw [← Nat.pow_add] at h2
  apply Classical.byContradiction
  intro hn
  have := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show b+L*count c i n < n by omega)
  omega

theorem zero_run {c q D N} (hc : Carry c q D N)
    {i r} (hi : N ≤ i) (hz : ∀ k, k < r → c (i+k)=0) :
    D i = 2^r * D (i+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he := (hc (i+r) (by omega)).2
    rw [hz r (by omega),Nat.mul_zero,Nat.add_zero] at he
    rw [Nat.pow_succ,Nat.mul_assoc,← Nat.add_assoc,he]
    exact ih (fun k hk => hz k (by omega))

theorem carry_bound {c q D N} (hc : Carry c q D N)
    {i M} (hi : N ≤ i) (hm : ∀ j, N ≤ j → j < i → c j ≤ M) :
    D i ≤ D N + q*M := by
  induction hi with
  | refl => omega
  | @step j hj ih =>
    have h := ih (fun k hk hkj => hm k hk (by omega))
    have hq := Nat.mul_le_mul_left q (hm j hj (by omega))
    have he := (hc j hj).2
    change D (j+1) ≤ _
    omega

theorem gap_bound {c q D N} (hc : Carry c q D N)
    {i r M} (hi : N ≤ i) (hz : ∀ k, k < r → c (i+k)=0)
    (hm : ∀ j, N ≤ j → j < i → c j ≤ M) :
    2^r ≤ D N + q*M := by
  have he := zero_run hc hi hz
  have hp := Nat.mul_le_mul_left (2^r) (hc (i+r) (by omega)).1
  rw [Nat.mul_one] at hp
  have := carry_bound hc hi hm
  omega

/-- If the count on arbitrarily long blocks grows sublinearly for a fixed late
starting index (for every cutoff), there is no ordinary rational limit. -/
def Sparse (c : Nat → Nat) : Prop :=
  ∀ N L, ∃ i, N ≤ i ∧ ∀ b, ∃ n, b + L * count c i n < n

theorem sparse_irrational {s} (hr : Rows s) (hm : Often s) (hs : Sparse (digit s)) :
    ∀ q, 1 ≤ q → ¬ HasRatio (s 0) q := by
  intro q hq ha
  obtain ⟨N,D,hc⟩ := (ratio_carry hr hm hq).mp ha
  obtain ⟨i,hi,h⟩ := hs N q
  obtain ⟨n,hn⟩ := h (D i)
  have hl : 1+q ≤ 2^q := by have : q < 2^q := Nat.lt_two_pow_self; omega
  have hb : D i ≤ 2^(D i) := Nat.le_of_lt Nat.lt_two_pow_self
  exact Nat.not_lt_of_le (density hc hl hi hb n) hn

/-- Under an ordinary integer limit every zero cell incurs an additional unit
of cost. The term D i covers all initial and endpoint effects. -/
def zeros (c : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => zeros c i n + (if c (i+n)=0 then 1 else 0)

theorem zero_cost {c q D N} (hc : Carry c q D N) {i} (hi : N ≤ i) (n : Nat) :
    n + zeros c i n + 2*D (i+n) ≤ q * count c i n + 2*D i := by
  induction n with
  | zero => simp [count,zeros]
  | succ n ih =>
    have h := hc (i+n) (by omega)
    have h' := (hc (i+n+1) (by omega)).1
    rw [zeros,count,Nat.mul_add,← Nat.add_assoc i n 1]
    split
    · rename_i hz
      rw [hz,Nat.mul_zero] at h ⊢; omega
    · omega

end RumorH1.CarryBounds
