import H1Adjacent

namespace RumorH1.RecordChain
open RumorH1 RumorH1.Fold RumorH1.Columns RumorH1.KernelSplit RumorH1.Adjacent
  RumorH1.UnitChain RumorH1.SmallHit RumorH1.ExitSieve RumorH1.SparseLex
  RumorH1.Lex RumorH1.Observe RumorH1.Dyadic RumorH1.Bits RumorH1.Four

/-- The first edge only seeds the row comparison. Every subsequent edge is checked. -/
def Rows (s : Nat → Nat) : Prop :=
  Eligible (s 0) ∧ (∀ i, Edge (s i) (s (i+1))) ∧
    ∀ i, MatchRows (s i) (s (i+1)) (s (i+2))

def Mark (s : Nat → Nat) (i : Nat) : Prop :=
  0 < K0 (s i) (s (i+1)-s i)

def Often (s : Nat → Nat) : Prop := ∀ b, ∃ i, b < i ∧ Mark s i

theorem chain_rows {s} (hc : Chain s) : Rows s := by
  have he : ∀ i, Edge (s i) (s (i+1)) := by
    intro i
    have := (chain_run hc i).2.1.1
    exact link_edge (by omega) (hc.2 i)
  refine ⟨hc.1,he,?_⟩
  intro i
  have := (chain_run hc i).2.1.1
  exact (adjacent_test (by omega) (he i) (he (i+1))).mpr (hc.2 (i+1))

theorem rows_tail {s} (hr : Rows s) : ¬ Dies (s 1) 1 := by
  have hpos : ∀ i, 1 ≤ s i := by
    intro i
    induction i with
    | zero => have := hr.1.1; omega
    | succ i ih => have := (hr.2.1 i).1; omega
  have link : ∀ i, Link (s (i+1)) (s (i+2)) := fun i =>
    (adjacent_test (hpos i) (hr.2.1 i) (hr.2.1 (i+1))).mp (hr.2.2 i)
  have h16 : 16 ≤ s 1 := by have := hr.1.1; have h01 : s 0 < s 1 := (hr.2.1 0).1; omega
  have h2 := (link_spec h16 (link 0)).2.2.1
  have hc : Chain (fun i => s (i+2)) := ⟨h2,fun i => link (i+1)⟩
  intro hd
  have h := (link_spec h16 (link 0)).2.2.2
  obtain ⟨k,hk⟩ := hd
  apply chain_never_dies hc
  change Dies (s 2) 1
  have hi : s 1 < s 2 := (hr.2.1 1).1
  refine ⟨k,?_⟩
  have hz := zero_at_of_dies_of_le hk (show k ≤ s 2-s 1+k by omega)
  rw [run_add,h,show s 1+(s 2-s 1)=s 2 by omega] at hz
  exact hz

theorem all_iff_rows :
    AllDie ↔ HasSmallWord ∧ ¬ ∃ s, Rows s := by
  constructor
  · intro ha
    refine ⟨(h1_iff_word_noChain.mp ha).1,?_⟩
    rintro ⟨s,hr⟩
    have h01 : s 0 < s 1 := (hr.2.1 0).1
    exact rows_tail hr (ha _ _ (by decide) (by omega))
  · rintro ⟨hw,h⟩
    apply h1_iff_word_noChain.mpr
    refine ⟨hw,?_⟩
    rintro ⟨s,hc⟩
    exact h ⟨s,chain_rows hc⟩

theorem exact_at {t x h} : 0 < col t x h 0 ↔ ∃ w, Exact t x w ∧ w.length=h := by
  rw [col_pos]
  constructor
  · rintro ⟨w,hb,rfl,he⟩
    exact ⟨w,⟨hb,by simpa using he⟩,rfl⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw.1,rfl,by simpa using hw.2⟩

theorem monotone_col (t x h : Nat) : col t x h 0 ≤ col t x (h+1) 0 := by
  rw [col_poly,col_poly,if_pos (Nat.zero_le _),if_pos (Nat.zero_le _),
      Nat.sub_zero,Nat.sub_zero, RumorH1.PrefixCount.polyCoeff]
  rw [Nat.pow_succ,Nat.mul_right_comm (2^h) 2 x,Nat.mul_mod_left,
    if_pos rfl,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  omega

theorem monotone_le (t x : Nat) {h k} (hk : h ≤ k) : col t x h 0 ≤ col t x k 0 := by
  induction hk with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans ih (monotone_col _ _ _)

private theorem vanishes {s} (hc : Chain s) {b}
    (hm : ∀ i, b ≤ i → ¬ Mark s i) (n : Nat) :
    ∀ i, b ≤ i → Low (s i) n = 0 ∧ K0 (s i) n = 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hi
    have he := (chain_rows hc).2.1 i
    have hv := he.1
    have hu : 1 ≤ s i := by have := (chain_run hc i).2.1.1; omega
    have hl := (edge_link hu he).mp (hc.2 i)
    have hh : K0 (s i) (s (i+1)-s i) = 0 := Nat.eq_zero_of_not_pos (hm i hi)
    by_cases hk : n ≤ s (i+1)-s i
    · have h1 : Low (s i) n ≤ Low (s i) (s (i+1)-s i) := monotone_le _ _ hk
      have h2 : K0 (s i) n ≤ K0 (s i) (s (i+1)-s i) := monotone_le _ _ hk
      omega
    let k := n-(s (i+1)-s i)
    have hn : n=s (i+1)-s i+k := by unfold k; omega
    obtain ⟨h1,h2⟩ := ih k (by unfold k; omega) (i+1) (by omega)
    rw [hn,shift_low hu he,shift_high hu he,hl,hh,h1,h2]
    simp

theorem often_of_words {s} (hc : Chain s) (ha : Everywhere HasWord) : Often s := by
  intro b
  apply Classical.byContradiction
  intro hn
  have hm : ∀ i, b+1 ≤ i → ¬ Mark s i := fun i hi h => hn ⟨i,hi,h⟩
  have := (chain_run hc (b+1)).2.1.1
  obtain ⟨w,hw⟩ := ha (s (b+1)) 1 (by decide) (by omega)
  have hpos : 0 < Low (s (b+1)) w.length := exact_at.mpr ⟨w,hw,rfl⟩
  have hz := (vanishes hc hm w.length (b+1) (by omega)).1
  omega

theorem all_iff_often {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasWord ∧ ¬ ∃ s, Rows s ∧ Often s := by
  constructor
  · intro ha
    refine ⟨restrict_K ?_,?_⟩
    · intro t x hp ht
      obtain ⟨k,hk⟩ := ha t x hp ht
      exact ⟨_,(greedy_best ht hk).1⟩
    · rintro ⟨s,hr,_⟩
      have h01 : s 0 < s 1 := (hr.2.1 0).1
      exact rows_tail hr (ha _ _ (by decide) (by omega))
  · rintro ⟨ho,hn⟩
    have ha := (onK_word_iff hs).mp ho
    apply h1_iff_word_noChain.mpr
    constructor
    · intro t x ht hx hx'
      obtain ⟨w,hw⟩ := ha t x (by omega) hx'
      obtain ⟨k,_,u,hb,hl,he⟩ := exact_has_primitive (by omega) hw
      refine ⟨k+1,0,by omega,by decide,u++[1],?_,by simp [hl],by simpa using he⟩
      intro a ha'
      rcases List.mem_append.mp ha' with h|h
      · exact hb a h
      · exact .inr (List.mem_singleton.mp h)
    · rintro ⟨s,hc⟩
      exact hn ⟨s,chain_rows hc,often_of_words hc ha⟩

end RumorH1.RecordChain
