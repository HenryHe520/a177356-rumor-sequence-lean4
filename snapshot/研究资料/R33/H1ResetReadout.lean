import H1TwoColumn

namespace RumorH1.ResetReadout
open RumorH1 RumorH1.Columns RumorH1.Fold RumorH1.EndpointMass
  RumorH1.TwoColumn RumorH1.UnitChain RumorH1.SignedTail
  RumorH1.Dyadic RumorH1.MirrorCount RumorH1.SmallHit

def readout (u h : Nat) := col (u-1) ((u+1)/2) (h+1) 2

def hitsTwo (t x : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => (if 2*x%(t+1)=2 then 1 else 0) + hitsTwo (t+1) (2*x%(t+1)) d

theorem value {u h} (hu : 4 ≤ u) (ho : u%2=1) (hh : 1 ≤ h)
    (hp : run u 1 h ≠ 0) :
    readout u h = if run u 1 h=2 then 2^units u 1 h else 0 := by
  have hb : run u 1 h < u+h := by
    cases h with
    | zero => omega
    | succ h => rw [run]; exact Nat.mod_lt _ (by omega)
  rw [readout,single_column hu ho,part,living_path (by decide) (by omega) hp]
  have hv : low (u+h) (run u 1 h)=2 ↔ run u 1 h=2 := by unfold low; omega
  simp only [hv]

private theorem counts {t x d} (ht : 4 ≤ t) (hx : x ≤ t)
    (hf : FirstSmall t x d 1) :
    hitsTwo t x d = mirrors t x d + if x=1 then 1 else 0 := by
  induction d generalizing t x with
  | zero => have := hf.1; omega
  | succ d ih =>
    let y := 2*x%(t+1)
    have hb : y < t+1 := Nat.mod_lt _ (by omega)
    have h2 : y=2 ↔ x=1 ∨ 2*x=t+3 := by
      unfold y
      by_cases ha : 2*x<t+1
      · rw [Nat.mod_eq_of_lt ha]; omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    have he : run (t+1) y d = 1 := by
      have h := hf.2.2.1
      rw [restart] at h; exact h
    have hs : hitsTwo (t+1) y d=mirrors (t+1) y d := by
      by_cases hd : d=0
      · rw [hd,hitsTwo,mirrors]
      have hn : 1 < y := hf.2.2.2 1 (by decide) (by omega)
      have hf' : FirstSmall (t+1) y d 1 := by
        refine ⟨by omega,by decide,he,?_⟩
        intro j hj hjd
        have h := hf.2.2.2 (j+1) (by omega) (by omega)
        rw [restart] at h; exact h
      rw [ih (by omega) (by omega) hf',if_neg (by omega),Nat.add_zero]
    rw [hitsTwo,mirrors,hs]
    unfold y at h2 ⊢
    split <;> split <;> split <;> omega

theorem hit_count {s} (hc : Chain s) (i : Nat) :
    hitsTwo (s i) 1 (s (i+1)-s i) = digit s i + 1 := by
  have ht := (chain_run hc i).2.1.1
  obtain ⟨d,he,hm⟩ := hc.2 i
  have hf := (first_small_iff_min_raw (A := s i) (y := 1) (by omega) (by omega)).mpr hm
  rw [digit_mirrors hc,he,Nat.add_sub_cancel_left,counts (by omega) (by omega) hf,if_pos rfl]

private theorem increment {u h} (hu : 4 ≤ u) (hp : run u 1 (h+1) ≠ 0) :
    units u 1 (h+1) = units u 1 h + if run u 1 (h+1)=1 then 1 else 0 := by
  have hb := run_le_layer (by omega : 1 ≤ u) (h+1)
  rw [units,living_path (by decide) (by omega) hp]
  have he : low (u+(h+1)) (run u 1 (h+1))=1 ↔ run u 1 (h+1)=1 := by unfold low; omega
  simp only [he]

theorem segment {s} (hc : Chain s) (i : Nat) :
    (∀ j, j < s (i+1)-s i →
      units (s 0) 1 (s i-s 0+j) = units (s 0) 1 (s i-s 0)) ∧
    units (s 0) 1 (s (i+1)-s 0) = units (s 0) 1 (s i-s 0)+1 := by
  have ht := hc.1.1
  obtain ⟨hl,hel,hv⟩ := chain_run hc i
  obtain ⟨d,he,hm⟩ := hc.2 i
  have ht' := hel.1
  have hf := (first_small_iff_min_raw (A := s i) (y := 1) (by omega) (by omega)).mpr hm
  have ha : ∀ j, run (s 0) 1 (s i-s 0+j)=run (s i) 1 j := by
    intro j
    rw [run_add,hv,show s 0+(s i-s 0)=s i by omega]
  have hi : ∀ j, j < d → units (s 0) 1 (s i-s 0+j)=units (s 0) 1 (s i-s 0) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hh := hf.2.2.2 (j+1) (by omega) hj
      rw [← ha,← Nat.add_assoc] at hh
      rw [← Nat.add_assoc,increment (by omega) (by omega),if_neg (by omega),Nat.add_zero]
      exact ih (by omega)
  refine ⟨by rwa [he,Nat.add_sub_cancel_left],?_⟩
  have hd := hf.1
  have hh := hf.2.2.1
  rw [← ha,show s i-s 0+d=s i-s 0+(d-1)+1 by omega] at hh
  rw [show s (i+1)-s 0=s i-s 0+(d-1)+1 by omega,increment (by omega) (by omega),
      if_pos hh,hi _ (by omega)]

theorem segment_value {s} (hc : Chain s) (i j : Nat) (hj : 1 ≤ j)
    (hk : j < s (i+1)-s i) :
    readout (s 0) (s i-s 0+j) = if run (s i) 1 j=2 then 2^i else 0 := by
  have hu := hc.1.1
  have ho : s 0%2=1 := by have := hc.1.2; omega
  have h0 : units (s 0) 1 (s i-s 0)=i := by
    clear hk
    induction i with
    | zero => rw [Nat.sub_self,units]
    | succ k ih => rw [(segment hc k).2,ih]
  have h1 := chain_run hc i
  have he : run (s 0) 1 (s i-s 0+j)=run (s i) 1 j := by
    have := h1.1
    rw [run_add,h1.2.2,show s 0+(s i-s 0)=s i by omega]
  have hn : run (s 0) 1 (s i-s 0+j) ≠ 0 := fun hz => chain_never_dies hc ⟨_,hz⟩
  rw [value (by omega) ho (by omega) hn,he,(segment hc i).1 j hk,h0]

end RumorH1.ResetReadout
