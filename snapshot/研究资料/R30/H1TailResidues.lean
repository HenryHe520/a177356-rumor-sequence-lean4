import H1RecordGain

namespace RumorH1.TailResidues
open RumorH1 RumorH1.KernelSplit RumorH1.Adjacent RumorH1.RecordChain

def total (u h : Nat) := Low u h + K0 u h

def NaturalTail (u a : Nat) : Prop :=
  ∀ b, ∃ h, ∀ k, h ≤ k → total u k % (2^b) = a % (2^b)

theorem total_step {u v} (hu : 1 ≤ u) (e : Edge u v) (k : Nat) :
    total u (v-u+k) = total u (v-u) + 2*total v k := by
  unfold total
  rw [shift_low hu e,shift_high hu e]
  omega

private theorem pos {s} (hr : Rows s) (i : Nat) : 1 ≤ s i := by
  induction i with
  | zero => have := hr.1.1; omega
  | succ i ih => have := (hr.2.1 i).1; omega

theorem stable {s} (hr : Rows s) (b i : Nat) :
    ∃ h, ∀ k, h ≤ k → total (s i) k % (2^b) = total (s i) h % (2^b) := by
  induction b generalizing i with
  | zero => exact ⟨0,by intro k _; rw [Nat.pow_zero]; omega⟩
  | succ b ih =>
    obtain ⟨h,hh⟩ := ih (i+1)
    let d := s (i+1)-s i
    refine ⟨d+h,?_⟩
    intro k hk
    have eq := hh (k-d) (by omega)
    have em : ∀ x, (2*x) % (2^(b+1)) = 2*(x%2^b) := by
      intro x
      rw [Nat.pow_succ,Nat.mul_comm (2^b),Nat.mul_mod_mul_left]
    rw [show k=d+(k-d) by omega]
    unfold d
    rw [total_step (pos hr i) (hr.2.1 i),total_step (pos hr i) (hr.2.1 i) h,
      Nat.add_mod,em,eq,← em,← Nat.add_mod]

theorem lift_tail {u v a} (hu : 1 ≤ u) (e : Edge u v) (ht : NaturalTail v a) :
    NaturalTail u (total u (v-u)+2*a) := by
  intro b
  obtain ⟨h,hh⟩ := ht b
  refine ⟨v-u+h,?_⟩
  intro k hk
  have he := hh (k-(v-u)) (by omega)
  rw [show k=v-u+(k-(v-u)) by omega,total_step hu e,Nat.add_mod,
      Nat.mul_mod,he,← Nat.mul_mod,← Nat.add_mod]

theorem unique_tail {u a b} (ha : NaturalTail u a) (hb : NaturalTail u b) : a=b := by
  let n := a+b
  have hn : a+b < 2^n := Nat.lt_two_pow_self
  obtain ⟨h,hh⟩ := ha n
  obtain ⟨k,hk⟩ := hb n
  have he := (hh (h+k) (by omega)).symm.trans (hk (h+k) (by omega))
  rwa [Nat.mod_eq_of_lt (by omega : a < 2^n),Nat.mod_eq_of_lt (by omega : b < 2^n)] at he

/-- A nonnegative ordinary limiting value at a later row forces one on each earlier row. -/
theorem propagate {s} (hr : Rows s) {i j : Nat} (hij : i ≤ j)
    (hj : ∃ a, NaturalTail (s j) a) : ∃ a, NaturalTail (s i) a := by
  induction hij with
  | refl => exact hj
  | @step j h ih =>
    obtain ⟨a,ha⟩ := hj
    exact ih ⟨_,lift_tail (pos hr j) (hr.2.1 j) ha⟩

theorem no_cofinal_natural {s} (hr : Rows s) (hm : Often s) :
    ∃ b, ∀ i, b ≤ i → ∀ a, ¬ NaturalTail (s i) a := by
  apply Classical.byContradiction
  intro hn
  have hall : ∀ i, ∃ a, NaturalTail (s i) a := by
    intro i
    apply Classical.byContradiction
    intro h
    exact hn ⟨i,fun j hj a ha => h (propagate hr hj ⟨a,ha⟩)⟩
  let f : Nat → Nat := fun i => Classical.choose (hall i)
  have hf : ∀ i, NaturalTail (s i) (f i) := fun i => Classical.choose_spec (hall i)
  have eq : ∀ i, f i = total (s i) (s (i+1)-s i)+2*f (i+1) :=
    fun i => unique_tail (hf i) (lift_tail (pos hr i) (hr.2.1 i) (hf (i+1)))
  have hb : ∀ i, 2^i * f i ≤ f 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have := Nat.mul_le_mul_left (2^i) (show 2*f (i+1) ≤ f i by have := eq i; omega)
      rw [Nat.pow_succ,Nat.mul_assoc]
      omega
  obtain ⟨i,hi,hm'⟩ := hm (f 0)
  have hpos : 1 ≤ f i := by
    have h := eq i
    unfold total at h
    unfold Mark at hm'
    omega
  have h := Nat.mul_le_mul_left (2^i) hpos
  rw [Nat.mul_one] at h
  have := hb i
  have : i < 2^i := Nat.lt_two_pow_self
  omega

/-- Two unit edges suffice for stabilization of the first upper row modulo two. -/
theorem freeze {u v w} (hu : 1 ≤ u) (e : Edge u v) (f : Edge v w) (k : Nat) :
    K0 u (w-u+k) = K0 u (w-u) + 2*total w k := by
  have hv := e.1
  have hw := f.1
  have h : w-u = v-u+(w-v) := by omega
  rw [h,Nat.add_assoc,shift_high hu e,shift_high hu e,
      shift_low (by omega) f,shift_high (by omega) f]
  unfold total
  omega

open RumorH1.ExitSieve RumorH1.Observe RumorH1.SparseLex RumorH1.Lex

theorem all_iff_residue {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasWord ∧
      ∀ s, Rows s → ∀ b, ∃ i a, b ≤ i ∧ NaturalTail (s i) a := by
  constructor
  · intro ha
    refine ⟨((all_iff_often hs).mp ha).1,?_⟩
    intro s hr
    exact False.elim (((all_iff_rows.mp ha).2) ⟨s,hr⟩)
  · rintro ⟨ho,h⟩
    apply (all_iff_often hs).mpr
    refine ⟨ho,?_⟩
    rintro ⟨s,hr,hm⟩
    obtain ⟨b,hb⟩ := no_cofinal_natural hr hm
    obtain ⟨i,a,hi,ha⟩ := h s hr b
    exact hb i hi a ha

end RumorH1.TailResidues
