import H1SquareBand

namespace RumorH1.KernelSplit
open RumorH1 RumorH1.Columns RumorH1.Fold

def K0 (u d : Nat) := col u (u+1) d 0
def K1 (u d : Nat) := col u (u+1) d 1
def Low (u d : Nat) := col u 1 d 0

def First (t x d : Nat) : Prop :=
  1 ≤ d ∧ 0 < col t x d 1 ∧ ∀ j, 1 ≤ j → j < d → col t x j 1 = 0

theorem wide_step {t x a : Nat} (hp : 1 ≤ x) (ht : x ≤ t+1) (ha : a ≤ 1) (h : Nat) :
    col t x (h+1) a = col (t+1) (topStep (t+1) x) h a +
      (if 2*x=t+1 ∧ a=0 then 1 else 0) +
      (if topStep (t+1) x = 1 then col (t+1) (t+2) h a else 0) := by
  by_cases hle : x ≤ t
  · exact col_step hp hle ha h
  by_cases ht0 : t=0
  · subst t
    have : x=1 := by omega
    subst x
    rw [col_head]; simp [topStep,Nat.add_comm]
  rw [col_head,if_pos (by omega : t+1 ≤ 2*x),col_outside (by omega : t+1+2 ≤ 2*x) ha]
  unfold topStep
  rw [if_neg (by omega : ¬ 2*x ≤ t+1),if_neg (by omega : ¬ (2*x=t+1 ∧ a=0)),
    if_neg (by omega : 2*x-(t+1) ≠ 1)]
  omega

theorem mirror_one {t x y h : Nat} (ht : 1 ≤ t) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (he : x+y=t+2) (hh : 1 ≤ h) : col t x h 1 = col t y h 1 := by
  induction h generalizing t x y with
  | zero => omega
  | succ h ih =>
    rw [wide_step hx (by omega) (by decide),wide_step hy (by omega) (by decide)]
    have hs : (topStep (t+1) x = 1 ∧ topStep (t+1) y = 1) ∨
        (topStep (t+1) x + topStep (t+1) y = t+3 ∧
          2 ≤ topStep (t+1) x ∧ 2 ≤ topStep (t+1) y) := by
      unfold topStep; split <;> split <;> omega
    rcases hs with ⟨ha,hb⟩|⟨hs,ha,hb⟩
    · rw [ha,hb]; simp
    rw [if_neg (by omega : topStep (t+1) x ≠ 1),
        if_neg (by omega : topStep (t+1) y ≠ 1)]
    have hh' : col (t+1) (topStep (t+1) x) h 1 =
        col (t+1) (topStep (t+1) y) h 1 := by
      cases h with
      | zero => rw [col_nil,col_nil,if_neg (by omega),if_neg (by omega)]
      | succ k => exact ih (by omega) (by omega) (by omega) hs (by omega)
    rw [hh']; simp

theorem k1_low {u h} (hu : 1 ≤ u) (hh : 1 ≤ h) : K1 u h = col u 1 h 1 :=
  mirror_one hu (by omega) (by decide) (by omega) hh

private theorem at_one {t x} (hp : 1 ≤ x) (ht : x ≤ t+1) :
    col t x 1 1 = if topStep (t+1) x = 1 then 1 else 0 := by
  rw [wide_step hp ht (by decide),col_nil,col_nil]
  simp

theorem split_at_first {t x d} (ht : 1 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t+1)
    (hf : First t x d) (k : Nat) :
    col t x (d+k) 0 = col t x d 0 + Low (t+d) k + K0 (t+d) k ∧
    col t x (d+k) 1 = col (t+d) 1 k 1 + K1 (t+d) k := by
  induction d generalizing t x with
  | zero => have := hf.1; omega
  | succ d ih =>
    rw [show d+1+k=d+k+1 by omega,wide_step hp hx (by decide),wide_step hp hx (by decide),
      wide_step hp hx (by decide : 1 ≤ 1)]
    by_cases he : topStep (t+1) x = 1
    · have hd : d=0 := by
        apply Classical.byContradiction; intro h
        have hv := hf.2.2 1 (by decide) (by omega)
        rw [at_one hp hx,if_pos he] at hv; omega
      subst d
      simp only [he,if_true,Nat.zero_add,col_nil,K0,K1,Low]
      rw [if_neg (by decide : (1:Nat) ≠ 0),if_neg (by omega : t+2 ≠ 0)]
      simp only [Nat.one_ne_zero,and_false,if_false]
      rw [show t+1+1=t+2 by omega]
      constructor <;> omega
    have hs : 1 ≤ topStep (t+1) x ∧ topStep (t+1) x ≤ t+1 := by
      unfold topStep; split <;> omega
    have eq : ∀ j, col t x (j+1) 1 = col (t+1) (topStep (t+1) x) j 1 := by
      intro j
      rw [wide_step hp hx (by decide)]; simp [he]
    have hd : 1 ≤ d := by
      have hv := hf.2.1
      by_cases hd : d=0
      · subst d; rw [at_one hp hx,if_neg he] at hv; omega
      omega
    have hf' : First (t+1) (topStep (t+1) x) d := by
      refine ⟨hd,by rw [← eq]; exact hf.2.1,?_⟩
      intro i hi hid
      rw [← eq]; exact hf.2.2 _ (by omega) (by omega)
    obtain ⟨h0,h1⟩ := ih (by omega) hs.1 (by omega) hf'
    rw [h0,h1,show t+(d+1)=t+1+d by omega]
    simp only [he,if_false,Nat.one_ne_zero,and_false,Nat.add_zero]
    exact ⟨by omega,trivial⟩

theorem first_odd {t x d} (ht : 1 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t+1) (hd : 1 ≤ d) :
    col t x d 1 % 2 = 1 ↔ First t x d := by
  constructor
  · intro ho
    have aux : ∀ n, 1 ≤ n → 0 < col t x n 1 → ∃ i, i ≤ n ∧ First t x i := by
      intro n hn hv
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases h : ∃ j, 1 ≤ j ∧ j < n ∧ 0 < col t x j 1
        · obtain ⟨j,hj,hjn,hv'⟩ := h
          obtain ⟨i,hi,hf⟩ := ih j hjn hj hv'
          exact ⟨i,by omega,hf⟩
        refine ⟨n,by omega,hn,hv,?_⟩
        intro j hj hjn
        apply Classical.byContradiction; intro hne
        exact h ⟨j,hj,hjn,by omega⟩
    obtain ⟨i,hi,hf⟩ := aux d hd (by omega)
    by_cases he : i=d
    · rwa [← he]
    have eq := (split_at_first ht hp hx hf (d-i)).2
    rw [show i+(d-i)=d by omega,k1_low (by omega) (by omega)] at eq
    omega
  · intro hf
    have eq := (split_at_first ht hp hx hf 0).2
    rw [Nat.add_zero,K1,col_nil,col_nil,if_pos rfl,if_neg (by omega : t+d+1 ≠ 1),Nat.add_zero] at eq
    rw [eq]

end RumorH1.KernelSplit
