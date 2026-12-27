import H1CarryBounds

namespace RumorH1.LayerCost
open RumorH1 RumorH1.Columns RumorH1.Fold RumorH1.UnitChain RumorH1.RecordChain
  RumorH1.KernelSplit RumorH1.Adjacent RumorH1.SignedTail RumorH1.CarryBounds

/-- The complementary distance y=t+2-x grows by at most a factor 2.
An upper boundary resets it to 2. A first unit costs a final factor 2^(g+1). -/
theorem factor {t x d g} (ht : 1 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t+1)
    (hg : 2^(g+1) ≤ t+2) (hf : First t x d) :
    2^(g*(col t x d 0+1)+1) ≤ 2^d*(t+2-x) := by
  induction d generalizing t x with
  | zero => have := hf.1; omega
  | succ d ih =>
    let y := topStep (t+1) x
    have hy : 1 ≤ y ∧ y ≤ t+1 := by unfold y topStep; split <;> omega
    have hone : col t x 1 1 = if y=1 then 1 else 0 := by
      rw [wide_step hp hx (by decide),col_nil,col_nil]
      unfold y; simp
    rw [wide_step hp hx (by decide)]
    by_cases he : y=1
    · have hd : d=0 := by
        apply Classical.byContradiction; intro hn
        have h := hf.2.2 1 (by omega) (by omega)
        rw [hone,if_pos he] at h; omega
      have hx' : 2*x=t+2 := by unfold y topStep at he; split at he <;> omega
      subst d
      rw [show topStep (t+1) x=1 from he,col_nil,col_nil]
      simp [show 2*x≠t+1 by omega]
      omega
    have eq : ∀ j, col t x (j+1) 1 = col (t+1) y j 1 := by
      intro j
      rw [wide_step hp hx (by decide)]
      change col (t+1) y j 1 + _ + (if y=1 then _ else _) = _
      simp [he]
    have hd : 1 ≤ d := by
      by_cases hz : d=0
      · subst d
        have hb := hf.2.1
        rw [hone,if_neg he] at hb; omega
      omega
    have hfirst : First (t+1) y d := by
      refine ⟨hd,by rw [← eq]; exact hf.2.1,?_⟩
      intro i hi hid
      rw [← eq]; exact hf.2.2 _ (by omega) (by omega)
    have h := ih (by omega) hy.1 (by omega) (by omega) hfirst
    change 2^(g*(col (t+1) y d 0 + _ + (if y=1 then _ else _) + 1)+1) ≤ _
    rw [if_neg he,Nat.pow_succ 2 d]
    simp only [Nat.add_zero,and_true]
    by_cases hb : 2*x=t+1
    · rw [if_pos hb]
      have hy' : y=t+1 := by unfold y topStep; rw [if_pos (by omega)]; omega
      rw [show t+1+2-y=2 by omega] at h
      rw [show g*(col (t+1) y d 0+1+1)+1=g*(col (t+1) y d 0+1)+1+g by
        rw [Nat.mul_succ g]; omega,Nat.pow_add]
      rw [Nat.pow_succ] at hg
      exact Nat.mul_le_mul h (by omega)
    · rw [if_neg hb,Nat.add_zero,Nat.mul_assoc]
      apply Nat.le_trans h
      apply Nat.mul_le_mul_left
      unfold y topStep
      split <;> omega

theorem one_gap {s} (hc : Chain s) (i g : Nat) (hg : 2^(g+1) ≤ s i+2) :
    s i+1+g*(digit s i+1) ≤ s (i+1) := by
  have ht : 1 ≤ s i := by have := (chain_run hc i).2.1.1; omega
  have he := (chain_rows hc).2.1 i
  have h := factor ht (by omega) (by omega) hg (edge_first ht he).2
  rw [show s i+2-(s i+1)=1 by omega,Nat.mul_one] at h
  rw [real_digit hc,K0]
  have := he.1
  apply Classical.byContradiction
  intro hn
  have := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (by omega : s (i+1)-s i < g*(col (s i) (s i+1) (s (i+1)-s i) 0+1)+1)
  omega

theorem block {s} (hc : Chain s) (i g : Nat) (hg : 2^(g+1) ≤ s i+2) (n : Nat) :
    s i + n + g*(n+count (digit s) i n) ≤ s (i+n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h := one_gap hc (i+n) g (by omega)
    rw [← Nat.add_assoc i n 1,count]
    rw [show n+1+(count (digit s) i n+digit s (i+n)) =
         n+count (digit s) i n+(digit s (i+n)+1) by omega,Nat.mul_add]
    omega

theorem rational_cost {s q L} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (hl : 1+q ≤ 2^L) (ha : HasRatio (s 0) q) :
    ∃ N, ∀ i, N ≤ i → ∃ b, ∀ g, 2^(g+1) ≤ s i+2 → ∀ n,
    L*(s i+n)+g*((L+1)*n) ≤ L*s (i+n)+g*b := by
  obtain ⟨N,D,hD⟩ := (ratio_carry (chain_rows hc) hm hq).mp ha
  refine ⟨N,?_⟩
  intro i hi
  refine ⟨D i,?_⟩
  intro g hg n
  have h := Nat.mul_le_mul_left L (block hc i g hg n)
  have hb : D i ≤ 2^(D i) := Nat.le_of_lt Nat.lt_two_pow_self
  have hd := Nat.mul_le_mul_left g (density hD hl hi hb n)
  rw [Nat.mul_add L (s i+n),Nat.mul_left_comm L g,Nat.mul_add L n,Nat.mul_add g] at h
  rw [Nat.mul_add] at hd
  rw [Nat.succ_mul,Nat.mul_add g]
  omega

end RumorH1.LayerCost
