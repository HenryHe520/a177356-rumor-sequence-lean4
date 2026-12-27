import H1Synthesis

/-! A177356 H1, round 24. Unit returns, including the no-successor case. -/
namespace RumorH1.UnitChain
open RumorH1 RumorH1.Dyadic RumorH1.SmallHit RumorH1.ExitSieve RumorH1.Synthesis

def Eligible (T : Nat) : Prop :=
  16 ≤ T ∧ (T % 16 = 11 ∨ T % 16 = 15)

def Link (T U : Nat) : Prop :=
  ∃ h, U = T+h ∧ MinRaw T 1 h 1

def Chain (s : Nat → Nat) : Prop :=
  Eligible (s 0) ∧ ∀ i, Link (s i) (s (i+1))

def UnitWord : Prop :=
  ∀ T, Eligible T → ∃ h r, Raw T 1 h r

def NoChain : Prop := ¬ ∃ s, Chain s

theorem link_spec {T U : Nat} (ht : 16 ≤ T) (hl : Link T U) :
    T+4 ≤ U ∧ U % 4 = 3 ∧ Eligible U ∧ run T 1 (U-T) = 1 := by
  obtain ⟨h, rfl, hm⟩ := hl
  have hf := (first_small_iff_min_raw (by omega : 1 ≤ T) (by omega : 1 ≤ T)).mpr hm
  have hp := hf.1
  have he := hf.2.2.1
  have h1 : run T 1 1 = 2 := Nat.mod_eq_of_lt (by omega : 2*1 < T+1)
  have h2 : run T 1 2 = 4 := by
    rw [run, h1, Nat.mod_eq_of_lt (by omega)]
  have h3 : run T 1 3 = 8 := by
    rw [run, h2, Nat.mod_eq_of_lt (by omega)]
  have hh : 4 ≤ h := by
    apply Classical.byContradiction
    intro hh
    rcases (show h = 1 ∨ h = 2 ∨ h = 3 by omega) with h' | h' | h' <;>
      subst h <;> omega
  have hmod := unit_layer_mod16 (by omega : 1 ≤ T) hh he
  rw [Nat.add_sub_cancel_left]
  exact ⟨by omega, by omega, ⟨by omega, hmod⟩, he⟩

theorem chain_run {s : Nat → Nat} (hc : Chain s) (i : Nat) :
    s 0 + 4*i ≤ s i ∧ Eligible (s i) ∧ run (s 0) 1 (s i - s 0) = 1 := by
  induction i with
  | zero => exact ⟨by omega, hc.1, by simp [run]⟩
  | succ i ih =>
    obtain ⟨hg, _, hu, hv⟩ := link_spec ih.2.1.1 (hc.2 i)
    have hle := ih.1
    refine ⟨by omega, hu, ?_⟩
    rw [show s (i+1) - s 0 = s i - s 0 + (s (i+1) - s i) by omega,
      run_add, ih.2.2, show s 0 + (s i - s 0) = s i by omega]
    exact hv

theorem chain_never_dies {s : Nat → Nat} (hc : Chain s) : ¬ Dies (s 0) 1 := by
  rintro ⟨k, hk⟩
  obtain ⟨hle, _, hv⟩ := chain_run hc k
  have hz := zero_at_of_dies_of_le (d := s k - s 0) hk (by omega)
  omega

private theorem first_of_word {T : Nat} (ht : 16 ≤ T)
    (hw : ∃ h r, Raw T 1 h r) : ∃ j r, FirstSmall T 1 j r := by
  obtain ⟨h, r, hr⟩ := hw
  obtain ⟨i, hi, _, hs⟩ := raw_forces_small (by omega) (by omega) hr
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases hc : ClearBefore T 1 i
    · exact ⟨i, _, hi, hs, rfl, hc⟩
    · unfold ClearBefore at hc
      have hex : ∃ j, 1 ≤ j ∧ j < i ∧ run T 1 j ≤ 1 := by
        apply Classical.byContradiction
        intro he
        apply hc
        intro j hj hji
        have hn : ¬ run T 1 j ≤ 1 := fun h => he ⟨j,hj,hji,h⟩
        omega
      obtain ⟨j, hj, hji, hjv⟩ := hex
      exact ih j hji hj (by omega) hjv

theorem chain_of_survivor (hw : UnitWord) {T : Nat} (ht : Eligible T)
    (hd : ¬ Dies T 1) : ∃ s, Chain s ∧ s 0 = T := by
  let V := {n : Nat // Eligible n ∧ ¬ Dies n 1}
  have step : ∀ v : V, ∃ u : V, Link v.val u.val := by
    intro v
    have hv := v.property.1.1
    have hnd := v.property.2
    obtain ⟨h, r, hf⟩ := first_of_word hv (hw _ v.property.1)
    have hr := hf.2.1
    have he := hf.2.2.1
    have hn : r ≠ 0 := fun hz => hnd ⟨h, he.trans hz⟩
    have ho : r = 1 := by omega
    rw [ho] at hf he
    have hl : Link v.val (v.val+h) :=
      ⟨h, rfl, (first_small_iff_min_raw (by omega) (by omega)).mp hf⟩
    have hu := (link_spec hv hl).2.2.1
    have hnu : ¬ Dies (v.val+h) 1 := by
      rintro ⟨k,hk⟩
      apply hnd
      exact ⟨h+k, by rw [run_add, he]; exact hk⟩
    exact ⟨⟨_,hu,hnu⟩, hl⟩
  let f : Nat → V := Nat.rec (motive := fun _ => V) ⟨T,ht,hd⟩
    (fun _ v => Classical.choose (step v))
  exact ⟨fun i => (f i).val, ⟨ht, fun i => Classical.choose_spec (step (f i))⟩, rfl⟩

theorem unit_iff_word_noChain : UnitDies ↔ UnitWord ∧ NoChain := by
  constructor
  · intro hu
    constructor
    · intro T ht
      obtain ⟨k,hk⟩ := hu T ht.1 ht.2
      have hpos : 1 ≤ k := by
        cases k with
        | zero => simp [run] at hk
        | succ k => omega
      have hT := ht.1
      have hv : 1 ≤ T := by omega
      have ha := RumorH1.Bits.run_affine T 1 k hv
      refine ⟨k, 0, hpos, by decide, RumorH1.Bits.bits T 1 k,
        bits_mem hv k, bits_length T 1 k, ?_⟩
      rw [Nat.mul_comm T]
      omega
    · rintro ⟨s, hs⟩
      exact chain_never_dies hs (hu _ hs.1.1 hs.1.2)
  · rintro ⟨hw,hn⟩ T ht hm
    apply Classical.byContradiction
    intro hd
    obtain ⟨s,hs,_⟩ := chain_of_survivor hw ⟨ht,hm⟩ hd
    exact hn ⟨s,hs⟩

theorem h1_iff_kept_unit_noChain : AllDie ↔ KeptWord ∧ UnitWord ∧ NoChain := by
  rw [h1_iff_keptWord_and_unit, unit_iff_word_noChain]

theorem h1_iff_word_noChain : AllDie ↔ HasSmallWord ∧ NoChain := by
  rw [h1_iff_word_and_unit, unit_iff_word_noChain]
  constructor
  · exact fun h => ⟨h.1,h.2.2⟩
  · rintro ⟨hw,hn⟩
    refine ⟨hw, ?_, hn⟩
    intro T ht
    obtain ⟨h,r,hf⟩ := unit_next_small_exists hw ht.1
    have hv : 1 ≤ T := Nat.le_trans (by decide) ht.1
    exact ⟨h,r,((first_small_iff_min_raw hv hv).mp hf).1⟩

end RumorH1.UnitChain
