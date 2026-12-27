import H1UnitChain

/-! Positive endpoints of arbitrary binary words in the moving modulus model.
The formal relation has no prefix admissibility or length restrictions. -/
namespace RumorH1.Fold
open RumorH1 RumorH1.Four RumorH1.Dyadic RumorH1.SmallHit
  RumorH1.FirstHit RumorH1.SecondDiff RumorH1.ExitSieve

def Rep (t y k r : Nat) : Prop :=
  ∃ w : List Nat, Binary w ∧ w.length = k ∧ 2^k*y = t*Cw w + Dw w + r

def topStep (n z : Nat) : Nat := if 2*z ≤ n then 2*z else 2*z-n

def top (t y : Nat) : Nat → Nat
  | 0 => y
  | k+1 => topStep (t+k+1) (top t y k)

def Seen (t y k : Nat) : Prop :=
  ∃ i, 1 ≤ i ∧ i ≤ k ∧ top t y i = 1

private theorem split_end (w : List Nat) (hw : 0 < w.length) :
    ∃ v b, w = v ++ [b] := by
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    by_cases he : w = []
    · exact ⟨[],a,by simp [he]⟩
    obtain ⟨v,b,h⟩ := ih (by cases w <;> simp_all)
    exact ⟨a::v,b, by simp [h]⟩

private theorem extend_eq (t : Nat) (v : List Nat) (b r : Nat) :
    t*Cw (v ++ [b]) + Dw (v ++ [b]) + r =
    2*(t*Cw v + Dw v) + b*(t+v.length+1) + r := by
  rw [Cw_append,Dw_append]
  simp only [List.length_singleton,Cw,Dw,List.length_nil,Nat.pow_zero,Nat.pow_one]
  grind

theorem rep_zero {t y r : Nat} : Rep t y 0 r ↔ r = y := by
  constructor
  · rintro ⟨w,_,hl,he⟩
    have hw : w = [] := List.length_eq_zero_iff.mp hl
    subst w
    simpa [Cw,Dw] using he.symm
  · rintro rfl
    exact ⟨[],by simp [Binary],rfl,by simp [Cw,Dw]⟩

theorem rep_step {t y k r : Nat} : Rep t y (k+1) r ↔
    ∃ v, Rep t y k v ∧ (2*v = r ∨ 2*v = t+k+1+r) := by
  constructor
  · rintro ⟨w,hb,hl,he⟩
    obtain ⟨u,b,rfl⟩ := split_end w (by omega)
    have hu : u.length = k := by simpa using hl
    have hbit := hb b (by simp)
    have hbu : Binary u := fun a ha => hb a (by simp [ha])
    rw [extend_eq,hu,Nat.pow_succ,Nat.mul_right_comm (2^k) 2] at he
    refine ⟨2^k*y-(t*Cw u+Dw u), ⟨u,hbu,hu,by omega⟩, ?_⟩
    rcases hbit with h | h <;> rw [h] at he <;> simp only [Nat.zero_mul,Nat.one_mul] at he <;> omega
  · rintro ⟨v,⟨u,hb,hl,he⟩,hs⟩
    have ext : ∀ b : Nat, (b = 0 ∨ b = 1) → 2*v = b*(t+k+1)+r →
        Rep t y (k+1) r := by
      intro b hbit hstep
      refine ⟨u++[b],?_,by simp [hl],?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hb a h
        · rw [List.mem_singleton.mp h]; exact hbit
      · rw [extend_eq,hl,Nat.pow_succ,Nat.mul_right_comm (2^k) 2]
        omega
    rcases hs with h | h
    · exact ext 0 (by decide) (by simpa)
    · exact ext 1 (by decide) (by simpa)

theorem top_bounds {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    1 ≤ top t y k ∧ top t y k ≤ t+k := by
  induction k with
  | zero => exact ⟨hy,ht⟩
  | succ k ih =>
    rw [top]
    unfold topStep
    split <;> omega

theorem seen_succ {t y k : Nat} : Seen t y (k+1) ↔ Seen t y k ∨ top t y (k+1) = 1 := by
  constructor
  · rintro ⟨i,hi,hk,he⟩
    by_cases h : i = k+1
    · exact Or.inr (h ▸ he)
    exact Or.inl ⟨i,hi,by omega,he⟩
  · rintro (⟨i,hi,hk,he⟩|h)
    · exact ⟨i,hi,by omega,he⟩
    · exact ⟨k+1,by omega,by omega,h⟩

theorem top_rep {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    Rep t y k (top t y k) := by
  induction k with
  | zero => exact rep_zero.mpr rfl
  | succ k ih =>
    have hb := top_bounds hy ht k
    refine rep_step.mpr ⟨_,ih,?_⟩
    rw [top]
    unfold topStep
    split <;> omega

/-- All formal positive endpoints in [1,n+1] are classified by at most
two values. The second value becomes available precisely after a unit seam,
except when both values coincide. -/
theorem positive_iff {t y k r : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hr : 1 ≤ r) (hr' : r ≤ t+k+1) :
    Rep t y k r ↔ r = top t y k ∨ (Seen t y k ∧ r+top t y k = t+k+2) := by
  induction k generalizing r with
  | zero =>
    rw [rep_zero,top]
    have hn : ¬ Seen t y 0 := by rintro ⟨i,h,h',_⟩; omega
    simp [hn]
  | succ k ih =>
    have hb := top_bounds hy ht k
    constructor
    · intro h
      obtain ⟨v,hv,he⟩ := rep_step.mp h
      have hpre := (ih (by omega : 1 ≤ v) (by omega)).mp hv
      rw [seen_succ,top]
      unfold topStep
      rcases hpre with heq|⟨hs,heq⟩
      · split <;> omega
      · simp only [hs,true_or,true_and]
        split <;> omega
    · rintro (rfl|⟨hs,he⟩)
      · exact top_rep hy ht _
      rw [seen_succ] at hs
      rw [top] at he hs
      unfold topStep at he hs
      rcases hs with hs|hs
      · let u := t+k+2-top t y k
        have hul : 1 ≤ u := by unfold u; omega
        have huu : u ≤ t+k+1 := by unfold u; omega
        have hu := (ih hul huu).mpr (Or.inr ⟨hs,by unfold u; omega⟩)
        refine rep_step.mpr ⟨u,hu,?_⟩
        unfold u
        split at he <;> omega
      · refine rep_step.mpr ⟨_,top_rep hy ht k,?_⟩
        split at he <;> split at hs <;> omega


theorem unit_exact {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Rep t y k 1 ↔ top t y k = 1 := by
  have hb := top_bounds hy ht k
  rw [positive_iff hy ht (by decide) (by omega)]
  omega

theorem top_or_zero {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    run t y k = top t y k ∨ run t y k = 0 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    rw [run,top]
    unfold topStep
    rcases ih with h | h
    · have hb := top_bounds hy ht k
      rw [h]
      split
      · rename_i he
        rcases Nat.eq_or_lt_of_le he with ho | ho
        · right; rw [ho,Nat.mod_self]
        · left; exact Nat.mod_eq_of_lt ho
      · left
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    · right; simp [h]

theorem raw_one_at_time {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hw : Raw t y k 1) :
    run t y k = 0 ∨ run t y k = 1 := by
  have he := (unit_exact hy ht).mp hw.2.2
  have h := top_or_zero hy ht k
  omega

/-- A primitive zero word is a formal binary word with last digit 1. -/
def Primitive (t y h : Nat) : Prop :=
  ∃ u : List Nat, Binary u ∧ u.length+1 = h ∧
    2^h*y = t*Cw (u++[1]) + Dw (u++[1])

theorem primitive_step {t y k : Nat} :
    Primitive t y (k+1) ↔ ∃ v, Rep t y k v ∧ 2*v = t+k+1 := by
  constructor
  · rintro ⟨u,hb,hl,he⟩
    have hu : u.length = k := by omega
    have h := extend_eq t u 1 0
    rw [Nat.add_zero, Nat.one_mul, Nat.add_zero,hu] at h
    rw [h,Nat.pow_succ,Nat.mul_right_comm (2^k) 2] at he
    exact ⟨2^k*y-(t*Cw u+Dw u),⟨u,hb,hu,by omega⟩,by omega⟩
  · rintro ⟨v,⟨u,hb,hl,he⟩,hv⟩
    have h := extend_eq t u 1 0
    rw [Nat.add_zero, Nat.one_mul, Nat.add_zero,hl] at h
    refine ⟨u,hb,by omega,?_⟩
    rw [h,Nat.pow_succ,Nat.mul_right_comm (2^k) 2]
    omega

theorem primitive_exact {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Primitive t y (k+1) ↔
      2*top t y k = t+k+1 ∨ (Seen t y k ∧ 2*top t y k = t+k+3) := by
  rw [primitive_step]
  have hb := top_bounds hy ht k
  constructor
  · rintro ⟨v,hv,he⟩
    have h := (positive_iff hy ht (by omega : 1 ≤ v) (by omega)).mp hv
    rcases h with h|⟨hs,h⟩
    · left; omega
    · right; exact ⟨hs,by omega⟩
  · rintro (h|⟨hs,h⟩)
    · exact ⟨_,top_rep hy ht k,h⟩
    · let v := t+k+2-top t y k
      have hv : v + top t y k = t+k+2 := by unfold v; omega
      exact ⟨v,(positive_iff hy ht (by omega) (by omega)).mpr (.inr ⟨hs,hv⟩),by omega⟩

theorem primitive_at_time {t y h : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hw : Primitive t y h) : run t y h = 0 ∨ run t y h = 2 := by
  cases h with
  | zero => obtain ⟨_,_,hl,_⟩ := hw; omega
  | succ k =>
    have hb := top_bounds hy ht k
    rw [run]
    rcases top_or_zero hy ht k with he|he
    · rw [he]
      rcases (primitive_exact hy ht).mp hw with h|⟨_,h⟩
      · left; rw [h,Nat.mod_self]
      · right
        rw [h,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
    · left; simp [he]


/-- The positive-remainder process detects actual termination via the
upper boundary. Even after a previous death this process keeps running. -/
theorem dies_iff_boundary {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Dies t y ↔ ∃ k, 2*top t y k = t+k+1 := by
  constructor
  · rintro ⟨k,hk⟩
    induction k with
    | zero => simp [run] at hk; omega
    | succ k ih =>
      by_cases hz : run t y k = 0
      · exact ih hz
      have he := (top_or_zero hy ht k).resolve_right hz
      have hb := top_bounds hy ht k
      rw [run,he] at hk
      refine ⟨k,?_⟩
      by_cases h : 2*top t y k < t+k+1
      · rw [Nat.mod_eq_of_lt h] at hk
        omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hk
      omega
  · rintro ⟨k,hk⟩
    rcases top_or_zero hy ht k with he|he
    · exact ⟨k+1,by rw [run,he,hk,Nat.mod_self]⟩
    · exact ⟨k,he⟩

theorem false_primitive_iff {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    (Primitive t y (k+1) ∧ run t y (k+1) ≠ 0) ↔
      ((∃ i, 1 ≤ i ∧ i ≤ k ∧ run t y i = 1) ∧ 2*run t y k = t+k+3) := by
  constructor
  · rintro ⟨hp,hn⟩
    have hpos : ∀ i, i ≤ k → run t y i = top t y i := by
      intro i hi
      rcases top_or_zero hy ht i with h|h
      · exact h
      · exact False.elim (hn (zero_at_of_dies_of_le h (by omega)))
    rcases (primitive_exact hy ht).mp hp with h | ⟨⟨i,hi,hik,hv⟩,h⟩
    · apply False.elim
      apply hn
      rw [run,hpos k (by omega),h,Nat.mod_self]
    · exact ⟨⟨i,hi,hik,(hpos i hik).trans hv⟩,by rw [hpos k (by omega),h]⟩
  · rintro ⟨⟨i,hi,hik,hv⟩,h⟩
    have hei := top_or_zero hy ht i
    have hek := top_or_zero hy ht k
    have hb := run_le_layer ht k
    refine ⟨(primitive_exact hy ht).mpr (.inr ⟨⟨i,hi,hik,by omega⟩,by omega⟩),?_⟩
    rw [run,h,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem top_add (t y k i : Nat) : top t y (k+i) = top (t+k) (top t y k) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.add_succ,top,top,ih,Nat.add_assoc t k i]

theorem all_iff_recurrent_boundary : AllDie ↔
    ∀ t y : Nat, 1 ≤ y → y ≤ t → ∀ M, ∃ k, M ≤ k ∧ 2*top t y k = t+k+1 := by
  constructor
  · intro hall t y hy ht M
    obtain ⟨ha,hb⟩ := top_bounds hy ht M
    obtain ⟨j,hj⟩ := (dies_iff_boundary ha hb).mp (hall _ _ ha hb)
    exact ⟨M+j, by omega, by rw [top_add, hj, Nat.add_assoc t M j]⟩
  · intro hw t y hy ht
    obtain ⟨k,_,hk⟩ := hw t y hy ht 0
    exact (dies_iff_boundary hy ht).mpr ⟨k,hk⟩

/-- A folded coordinate that does not remember the choice of side. -/
def low (n z : Nat) : Nat := min z (n+2-z)

def tent (t d : Nat) : Nat → Nat
  | 0 => d
  | k+1 => min (2*tent t d k) (t+k+3-2*tent t d k)

theorem top_fold {t y : Nat} (hy : 1 ≤ y) (ht : y ≤ t) (k : Nat) :
    low (t+k) (top t y k) = tent t (low t y) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tent,← ih,top]
    have hb := top_bounds hy ht k
    unfold low topStep
    split <;> omega

theorem rep_fold {t y k r : Nat} (hy : 1 ≤ y) (ht : y ≤ t)
    (hr : 1 ≤ r) (hr' : r ≤ t+k+1) (he : Rep t y k r) :
    low (t+k) r = tent t (low t y) k := by
  rw [← top_fold hy ht]
  have ho := (positive_iff hy ht hr hr').mp he
  unfold low
  rcases ho with h|⟨_,h⟩ <;> omega

theorem unit_iff_tent {t y k : Nat} (hy : 1 ≤ y) (ht : y ≤ t) :
    Rep t y k 1 ↔ tent t (low t y) k = 1 := by
  rw [unit_exact hy ht, ← top_fold hy ht]
  have hb := top_bounds hy ht k
  unfold low
  omega

end RumorH1.Fold
