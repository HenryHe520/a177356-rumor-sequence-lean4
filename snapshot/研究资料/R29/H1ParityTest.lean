import H1Renewal

namespace RumorH1.ParityTest
open RumorH1 RumorH1.Fold RumorH1.Columns RumorH1.Renewal RumorH1.Lex
  RumorH1.ExitSieve RumorH1.Observe RumorH1.SparseLex

/-- A finite system over F2. Only coefficient parities enter. -/
def Compatible (t x h : Nat) : Prop :=
  ∃ d : Nat → Nat, ∀ k, 1 ≤ k → k ≤ h →
    d k ≤ 1 ∧
    col t x k 1 % 2 = (conv t k 1 d + d k) % 2 ∧
    col t x k 0 % 2 = conv t k 0 d % 2

theorem lower {t k a} (ha : a ≤ 1) {d e : Nat → Nat}
    (he : ∀ i, 1 ≤ i → i < k → d i = e i) :
    conv t k a d = conv t k a e := by
  unfold conv
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  by_cases hl : j+1 < k
  · rw [he _ (by omega) hl]
  rw [show k-(j+1)=0 by omega,col_nil,if_neg (by omega : t+(j+1)+1 ≠ a)]
  simp

theorem forced {t x h} (hp : 1 ≤ x) (ht : x ≤ t) {d : Nat → Nat}
    (hd : ∀ k, 1 ≤ k → k ≤ h →
      d k ≤ 1 ∧ col t x k 1 % 2 = (conv t k 1 d + d k) % 2) :
    ∀ k, 1 ≤ k → k ≤ h → d k = unitBit t x k := by
  intro k hk kh
  induction k using Nat.strongRecOn with
  | ind k ih =>
    obtain ⟨hb,he⟩ := hd k hk kh
    have hl : conv t k 1 d = bill t x k 1 :=
      lower (by decide) (fun i hi hik => ih i hik hi (by omega))
    have hu : unitBit t x k ≤ 1 := by unfold unitBit; split <;> omega
    rw [one_column hp ht,hl] at he
    omega

theorem hits_eq_zero {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    hits t x h = 0 ↔ run t x h ≠ 0 := by
  induction h generalizing t x with
  | zero => simp [hits,run,show x ≠ 0 by omega]
  | succ h ih =>
    rw [hits,restart]
    by_cases he : 2*x = t+1
    · rw [if_pos he,he,Nat.mod_self,run_zero]; omega
    have h1 : 1 ≤ topStep (t+1) x := (top_bounds hp ht 1).1
    have h2 : topStep (t+1) x ≤ t+1 := (top_bounds hp ht 1).2
    have heq : 2*x%(t+1) = topStep (t+1) x := by
      unfold topStep
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [if_neg he,Nat.zero_add,heq,ih h1 h2]

theorem compatible_iff {t x} (hp : 1 ≤ x) (ht : x ≤ t) (h : Nat) :
    Compatible t x h ↔ run t x h ≠ 0 := by
  constructor
  · rintro ⟨d,hd⟩ hz
    have hne : hits t x h ≠ 0 := fun hh => (hits_eq_zero hp ht h).mp hh hz
    obtain ⟨k,kh,hk⟩ := first_one (Nat.pos_of_ne_zero hne)
    have hk1 : 1 ≤ k := by cases k with
      | zero => simp [hits] at hk
      | succ _ => omega
    have hd' := forced hp ht (h := h) (d := d) (fun j hj jh =>
      ⟨(hd j hj jh).1,(hd j hj jh).2.1⟩)
    have hl : conv t k 0 d = bill t x k 0 :=
      lower (by decide) (fun i hi hik => hd' i hi (by omega))
    have he := (hd k hk1 kh).2.2
    rw [zero_column hp ht,hk,hl] at he
    omega
  · intro hn
    refine ⟨unitBit t x,?_⟩
    intro k _ kh
    have hz : hits t x k = 0 := (hits_eq_zero hp ht k).mpr
      (fun hk => hn (zero_at_of_dies_of_le hk kh))
    refine ⟨by unfold unitBit; split <;> omega,?_,?_⟩
    · rw [one_column hp ht]; rfl
    · rw [zero_column hp ht,hz,Nat.add_zero]; rfl

theorem inconsistent_best {t x h} (hp : 1 ≤ x) (ht : x ≤ t)
    (hn : ¬ Compatible t x h) : Best t x (RumorH1.Bits.bits t x h) :=
  greedy_best ht (Classical.byContradiction fun hz => hn ((compatible_iff hp ht h).mpr hz))

theorem allDie_iff_inconsistent {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S (fun t x => ∃ h, ¬ Compatible t x h) := by
  constructor
  · intro ha
    apply restrict_K
    intro t x hp ht
    obtain ⟨h,hz⟩ := ha t x hp ht
    exact ⟨h,fun hc => (compatible_iff hp ht h).mp hc hz⟩
  · intro ho
    apply (allDie_iff_onK_best hs).mpr
    intro N r hd hN hS hK
    obtain ⟨h,hn⟩ := ho N r hd hN hS hK
    obtain ⟨hp,y,_,hy,rfl⟩ := hK
    have := RumorH1.Dyadic.run_le_layer hy N
    exact ⟨_,inconsistent_best hp (by omega) hn⟩

end RumorH1.ParityTest
