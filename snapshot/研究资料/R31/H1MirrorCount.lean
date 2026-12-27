import H1LayerCost

namespace RumorH1.MirrorCount
open RumorH1 RumorH1.Columns RumorH1.KernelSplit RumorH1.UnitChain
  RumorH1.SmallHit RumorH1.SignedTail RumorH1.Dyadic RumorH1.Fold

/-- Counts non-forced landings on 2, via the exact unreduced numerator. -/
def mirrors (t x : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => (if 2*x=t+3 then 1 else 0) + mirrors (t+1) (2*x%(t+1)) d

private theorem count_before {t x d} (ht : 2 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (hf : FirstSmall t x d 1) :
    col t (t+2-x) d 0 = mirrors t x d := by
  induction d generalizing t x with
  | zero => have := hf.1; omega
  | succ d ih =>
    let z := 2*x%(t+1)
    have hz : z < t+1 := Nat.mod_lt _ (by omega)
    have hr : run (t+1) z d = 1 := by
      have := hf.2.2.1
      rw [restart] at this; exact this
    have hl : 1 ≤ z := by
      apply Nat.pos_of_ne_zero
      intro he
      rw [he,run_zero] at hr; omega
    have step : topStep (t+1) (t+2-x) = if z=1 then 1 else t+3-z := by
      have he : z = if 2*x<t+1 then 2*x else 2*x-(t+1) := by
        unfold z; split
        · exact Nat.mod_eq_of_lt (by omega)
        · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      unfold topStep
      split at he <;> split <;> split <;> omega
    rw [wide_step (t := t) (x := t+2-x) (a := 0) (by omega) (by omega) (by decide),step,mirrors]
    cases d with
    | zero =>
      have h : z=1 := hr
      rw [if_pos h]
      simp [col_nil,mirrors]
      unfold z at h
      rw [Nat.mod_eq_sub_mod (by
        by_cases hc : 2*x<t+1
        · rw [Nat.mod_eq_of_lt hc] at h; omega
        · omega),Nat.mod_eq_of_lt (by omega)] at h
      split <;> split <;> omega
    | succ k =>
      have hz2 : 1 < z := hf.2.2.2 1 (by decide) (by omega)
      have hf' : FirstSmall (t+1) z (k+1) 1 := by
        refine ⟨by omega,by decide,hr,?_⟩
        intro i hi hik
        have h := hf.2.2.2 (i+1) (by omega) (by omega)
        rw [restart] at h; exact h
      rw [if_neg (by omega : z ≠ 1),if_neg (by omega : t+3-z ≠ 1)]
      have h := ih (by omega) hl (by omega) hf'
      rw [show t+3-z=t+1+2-z by omega,h]
      change _ = _ + mirrors (t+1) z (k+1)
      split <;> split <;> omega

theorem link_count {u v} (hu : 2 ≤ u) (he : Link u v) :
    K0 u (v-u) = mirrors u 1 (v-u) := by
  obtain ⟨d,rfl,h⟩ := he
  have hf := (first_small_iff_min_raw (A := u) (y := 1) (by omega) (by omega)).mpr h
  rw [K0,Nat.add_sub_cancel_left]
  have hm := count_before (x := 1) hu (by decide) (by omega) hf
  rw [show u+2-1=u+1 by omega] at hm
  exact hm

theorem digit_mirrors {s} (hc : Chain s) (i : Nat) :
    digit s i = mirrors (s i) 1 (s (i+1)-s i) := by
  have := (chain_run hc i).2.1.1
  rw [real_digit hc,link_count (by omega) (hc.2 i)]

end RumorH1.MirrorCount
