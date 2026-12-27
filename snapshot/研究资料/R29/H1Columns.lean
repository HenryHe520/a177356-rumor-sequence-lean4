import H1Balance
import H1Excursion

namespace RumorH1.Columns
open RumorH1 RumorH1.Four RumorH1.FirstHit RumorH1.Fold RumorH1.PrefixCount
  RumorH1.Lex

/-- Coefficient at 2^h*x-a, with negative indices giving zero. -/
def col (t x h a : Nat) : Nat :=
  (words h).countP (fun w => decide (2^h*x = weight t w + a))

theorem col_poly (t x h a : Nat) :
    col t x h a = if a ≤ 2^h*x then polyCoeff t h (2^h*x-a) else 0 := by
  unfold col
  split
  · rw [polyCoeff_eq_countP]
    apply List.countP_congr
    intro w _
    simp only [decide_eq_true_eq]
    omega
  · apply List.countP_eq_zero.mpr
    intro w _
    simp only [decide_eq_true_eq]
    omega

theorem col_pos {t x h a : Nat} : 0 < col t x h a ↔ Rep t x h a := by
  rw [col,List.countP_pos_iff]
  simp [mem_words,Rep,and_assoc]
  <;> rfl

private theorem extend_append (u v : List (List Nat)) :
    extendWords (u++v) = extendWords u ++ extendWords v := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [extendWords,ih]

private theorem extend_map (b : Nat) (u : List (List Nat)) :
    extendWords (u.map (List.cons b)) = (extendWords u).map (List.cons b) := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [extendWords,ih]

theorem words_head (h : Nat) :
    words (h+1) = (words h).map (List.cons 0) ++ (words h).map (List.cons 1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [words,ih,extend_append,extend_map,extend_map,← ih]
    rfl

private theorem head_calc (t x h a b : Nat) (w : List Nat) (hl : w.length = h) :
    2^(h+1)*x = weight t (b::w) + a ↔
    b*(t+1) ≤ 2*x ∧ 2^h*wnext t x b = weight (t+1) w + a := by
  have e : weight t (b::w) + a =
      2^h*(b*(t+1)) + (weight (t+1) w + a) := by
    simp only [weight,Cw,Dw,hl]
    grind
  rw [e,Nat.pow_succ,Nat.mul_assoc]
  constructor
  · intro he
    have hl' : b*(t+1) ≤ 2*x := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^h)
      omega
    refine ⟨hl',?_⟩
    rw [wnext,Nat.mul_sub,he]; omega
  · rintro ⟨hb,he⟩
    have hs : 2*x = b*(t+1)+wnext t x b := by unfold wnext; omega
    rw [hs,Nat.mul_add,he]

private theorem head_count (t x h a b : Nat) :
    ((words h).map (List.cons b)).countP
      (fun w => decide (2^(h+1)*x = weight t w + a)) =
    if b*(t+1) ≤ 2*x then col (t+1) (wnext t x b) h a else 0 := by
  rw [List.countP_map]
  split
  · rename_i hb
    apply List.countP_congr
    intro w hw
    simp only [Function.comp_apply,decide_eq_true_eq,
      head_calc t x h a b w ((mem_words h w).mp hw).2,hb,true_and]
  · rename_i hb
    apply List.countP_eq_zero.mpr
    intro w hw
    simp only [Function.comp_apply,decide_eq_true_eq,
      head_calc t x h a b w ((mem_words h w).mp hw).2,hb,false_and,not_false_eq_true]

theorem col_head (t x h a : Nat) :
    col t x (h+1) a = col (t+1) (2*x) h a +
      if t+1 ≤ 2*x then col (t+1) (2*x-(t+1)) h a else 0 := by
  rw [col,words_head,List.countP_append,head_count,head_count]
  simp [wnext]

theorem col_nil (t x a : Nat) : col t x 0 a = if x = a then 1 else 0 := by
  simp [col,words,weight,Cw,Dw]

theorem col_zero (t h a : Nat) : col t 0 h a = if a = 0 then 1 else 0 := by
  induction h generalizing t with
  | zero => simp [col_nil,eq_comm]
  | succ h ih => simp [col_head,ih]

theorem col_outside {t x a : Nat} (hx : t+2 ≤ x) (ha : a ≤ 1) (h : Nat) :
    col t x h a = 0 := by
  apply List.countP_eq_zero.mpr
  intro w hw
  obtain ⟨hb,hl⟩ := (mem_words h w).mp hw
  have hu := weight_max_bound t hb
  rw [hl,Nat.mul_comm (t+2)] at hu
  have hm := Nat.mul_le_mul_left (2^h) hx
  simp only [decide_eq_true_eq]
  omega

/-- Exactly two types of corrections to the positive representative. -/
theorem col_step {t x a : Nat} (_hp : 1 ≤ x) (_ht : x ≤ t) (ha : a ≤ 1) (h : Nat) :
    col t x (h+1) a = col (t+1) (topStep (t+1) x) h a +
      (if 2*x=t+1 ∧ a=0 then 1 else 0) +
      (if topStep (t+1) x = 1 then col (t+1) (t+2) h a else 0) := by
  rw [col_head]
  unfold topStep
  by_cases hl : 2*x < t+1
  · simp [show ¬ t+1 ≤ 2*x by omega,show 2*x ≤ t+1 by omega,
      show 2*x ≠ t+1 by omega,show 2*x ≠ 1 by omega]
  by_cases he : 2*x = t+1
  · rw [if_pos (by omega : t+1 ≤ 2*x),show 2*x-(t+1)=0 by omega,col_zero]
    simp [he,show t ≠ 0 by omega]
  rw [if_pos (by omega : t+1 ≤ 2*x),if_neg (by omega : ¬ 2*x ≤ t+1)]
  by_cases hu : 2*x=t+2
  · rw [if_pos (by omega : 2*x-(t+1)=1),if_neg (by omega : ¬ (2*x=t+1 ∧ a=0))]
    rw [hu]; omega
  rw [col_outside (by omega : t+1+2 ≤ 2*x) ha,
    if_neg (by omega : ¬ (2*x=t+1 ∧ a=0)),if_neg (by omega : 2*x-(t+1) ≠ 1)]
  omega

end RumorH1.Columns
