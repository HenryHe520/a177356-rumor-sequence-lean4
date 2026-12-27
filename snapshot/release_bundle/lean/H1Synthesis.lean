import H1SmallHit

/-!
A177356 H1. Synthesis of rounds 20 and 23.
The certificate search can be restricted to the positive even images
of kept vertices at their own observation layers. UnitDies remains open.
-/
namespace RumorH1.Synthesis
open RumorH1 RumorH1.Dyadic RumorH1.ExitSieve RumorH1.SmallHit

def KeptWord : Prop :=
  ∀ t x : Nat, Kept t x → ∃ h r, Raw (2*t) (posAt (2*t) t x) h r

theorem keptWord_of_hasSmallWord (hw : HasSmallWord) : KeptWord := by
  intro t x hk
  have ht : 10 ≤ t := hk.1.1
  obtain ⟨r, hr, hrt, he⟩ :=
    kept_block_range (N := t) (Nat.le_refl t) (by omega) hk
  exact hw (2*t) (posAt (2*t) t x) (by omega) (by omega) (by omega)

theorem h1_iff_keptWord_and_unit : AllDie ↔ KeptWord ∧ UnitDies := by
  constructor
  · intro hall
    obtain ⟨hw, hu⟩ := h1_iff_word_and_unit.mp hall
    exact ⟨keptWord_of_hasSmallWord hw, hu⟩
  · rintro ⟨hw, hu⟩
    apply h1_iff_kept.mpr
    intro t x hk
    have ht : 10 ≤ t := hk.1.1
    have hx : x ≤ t := hk.1.2.2.1
    obtain ⟨h, r, he⟩ := hw t x hk
    have hp : posAt (2*t) t x = run t x t := by
      unfold posAt
      rw [show 2*t-t = t by omega]
    rw [hp, show 2*t = t+t by omega] at he
    obtain ⟨i, hi, _, hs⟩ :=
      raw_forces_small (by omega) (run_le_layer hx t) he
    rw [← run_add] at hs
    by_cases hz : run t x (t+i) = 0
    · exact ⟨t+i, hz⟩
    have hone : run t x (t+i) = 1 := by omega
    have hm := unit_layer_mod16 hx (by omega) hone
    obtain ⟨k, hzero⟩ := hu (t+(t+i)) (by omega) hm
    refine ⟨(t+i)+k, ?_⟩
    rw [run_add t x (t+i) k, hone]
    exact hzero

end RumorH1.Synthesis
