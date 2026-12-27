import H1Columns

namespace RumorH1.Renewal
open RumorH1 RumorH1.Fold RumorH1.Columns RumorH1.ExitSieve
  RumorH1.Dyadic RumorH1.Observe RumorH1.SparseLex RumorH1.Lex

/-- The positive representative counts every upper boundary, even after death. -/
def hits (t x : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => (if 2*x=t+1 then 1 else 0) + hits (t+1) (topStep (t+1) x) h

def unitBit (t x i : Nat) : Nat := if 0 < col t x i 1 then 1 else 0

/-- Triangular convolution. The coefficient at a unit is used only once. -/
def conv (t h a : Nat) (d : Nat → Nat) : Nat :=
  ((List.range h).map (fun j =>
    d (j+1) * col (t+(j+1)) (t+(j+1)+1) (h-(j+1)) a)).sum

def bill (t x h a : Nat) : Nat := conv t h a (unitBit t x)

private theorem top_shift (t x i : Nat) :
    top t x (i+1) = top (t+1) (topStep (t+1) x) i := by
  rw [Nat.add_comm i 1,top_add]
  rfl

private theorem step_bound {t x} (hp : 1 ≤ x) (ht : x ≤ t) :
    1 ≤ topStep (t+1) x ∧ topStep (t+1) x ≤ t+1 :=
  top_bounds hp ht 1

theorem unit_bit {t x} (hp : 1 ≤ x) (ht : x ≤ t) (i : Nat) :
    unitBit t x i = if top t x i = 1 then 1 else 0 := by
  simp only [unitBit,col_pos,unit_exact hp ht]

theorem bill_step {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h a : Nat) :
    bill t x (h+1) a =
      (if topStep (t+1) x = 1 then col (t+1) (t+2) h a else 0)
      + bill (t+1) (topStep (t+1) x) h a := by
  obtain ⟨hp',ht'⟩ := step_bound hp ht
  unfold bill conv
  rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map]
  congr 1
  · rw [unit_bit hp ht,top_shift]
    by_cases e : topStep (t+1) x = 1 <;> simp [top,e]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply,unit_bit hp ht,unit_bit hp' ht',
      top_shift t x (j+1),Nat.succ_sub_succ_eq_sub]
    rw [show t+(j+1+1) = t+1+(j+1) by omega]

theorem zero_column {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    col t x h 0 = bill t x h 0 + hits t x h := by
  induction h generalizing t x with
  | zero => simp [col_nil,bill,conv,hits,show x ≠ 0 by omega]
  | succ h ih =>
    obtain ⟨hp',ht'⟩ := step_bound hp ht
    rw [col_step hp ht (by decide),bill_step hp ht,ih hp' ht',hits]
    simp only [and_true]
    omega

theorem one_column {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    col t x h 1 = bill t x h 1 + unitBit t x h := by
  induction h generalizing t x with
  | zero => rw [unit_bit hp ht,col_nil]; simp only [top,bill,conv,List.range_zero,List.map_nil,List.sum_nil,Nat.zero_add]; split <;> simp_all
  | succ h ih =>
    obtain ⟨hp',ht'⟩ := step_bound hp ht
    rw [col_step hp ht (by decide),bill_step hp ht,ih hp' ht',
      unit_bit hp ht,unit_bit hp' ht',top_shift]
    simp only [Nat.one_ne_zero,and_false,if_false]
    omega

theorem hits_positive {t x} (h : Nat) :
    0 < hits t x h ↔ ∃ i, i < h ∧ 2*top t x i = t+i+1 := by
  induction h generalizing t x with
  | zero => simp [hits]
  | succ h ih =>
    rw [hits,Nat.add_pos_iff_pos_or_pos,ih]
    constructor
    · rintro (he|⟨i,hi,he⟩)
      · exact ⟨0,by omega,by simp [top]; split at he <;> omega⟩
      · exact ⟨i+1,by omega,by rw [top_shift]; omega⟩
    · rintro ⟨i,hi,he⟩
      cases i with
      | zero => left; simp [top] at he; simp [he]
      | succ i =>
        right
        rw [top_shift] at he
        exact ⟨i,by omega,by omega⟩

theorem first_one {t x h} (hh : 0 < hits t x h) :
    ∃ k, k ≤ h ∧ hits t x k = 1 := by
  induction h generalizing t x with
  | zero => simp [hits] at hh
  | succ h ih =>
    by_cases he : 2*x=t+1
    · exact ⟨1,by omega,by simp [hits,he]⟩
    rw [hits,if_neg he,Nat.zero_add] at hh
    obtain ⟨k,hk,he'⟩ := ih hh
    exact ⟨k+1,by omega,by rw [hits,if_neg he,Nat.zero_add,he']⟩

def Signal (t x h : Nat) : Prop := col t x h 0 % 2 ≠ bill t x h 0 % 2

theorem signal_iff_dies {t x} (hp : 1 ≤ x) (ht : x ≤ t) :
    (∃ h, Signal t x h) ↔ Dies t x := by
  rw [dies_iff_boundary hp ht]
  constructor
  · rintro ⟨h,hs⟩
    unfold Signal at hs
    rw [zero_column hp ht] at hs
    obtain ⟨i,_,hi⟩ := (hits_positive h).mp (by omega : 0 < hits t x h)
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := first_one ((hits_positive (i+1)).mpr ⟨i,by omega,hi⟩)
    refine ⟨k,?_⟩
    unfold Signal
    rw [zero_column hp ht,hk]
    omega

theorem signal_best {t x} (hp : 1 ≤ x) (ht : x ≤ t) (hs : ∃ h, Signal t x h) :
    HasBest t x := by
  obtain ⟨k,hk⟩ := (signal_iff_dies hp ht).mp hs
  exact ⟨_,greedy_best ht hk⟩

theorem allDie_iff_signal {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S (fun t x => ∃ h, Signal t x h) := by
  constructor
  · intro ha
    exact restrict_K (fun t x hp ht => (signal_iff_dies hp ht).mpr (ha t x hp ht))
  · intro ho
    apply (allDie_iff_onK_best hs).mpr
    intro N r hd hN hS hK
    have h := ho N r hd hN hS hK
    obtain ⟨hp,y,_,hy,rfl⟩ := hK
    have := run_le_layer hy N
    exact signal_best hp (by omega) h

end RumorH1.Renewal
