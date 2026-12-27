import H1ParityTest
import H1MirrorCohort

namespace RumorH1.SquareBand
open RumorH1 RumorH1.Dyadic RumorH1.Fold RumorH1.Columns RumorH1.ParityTest
  RumorH1.MirrorCohort RumorH1.Excursion RumorH1.Renewal

/-- On the pair at layer u+1, the diagonal must die strictly first. -/
def DiagonalFirst (u : Nat) : Prop :=
  ∃ k, Compatible (u+1) 2 k ∧ ¬ Compatible (u+1) (u+1) k

private theorem shift {u : Nat} (hu : 2 ≤ u) (k : Nat) :
    run u 1 (k+1) = run (u+1) 2 k := by
  rw [restart,Nat.mod_eq_of_lt (by omega : 2*1 < u+1)]

theorem twoFirst_iff {u : Nat} (hu : 2 ≤ u) : TwoFirst u ↔ DiagonalFirst u := by
  let n := u+1
  have hn : 2 ≤ n := by unfold n; omega
  have he : n+2-2 = n := by omega
  have low := compatible_iff (by decide : 1 ≤ 2) hn
  have high := compatible_iff (by omega : 1 ≤ n) (Nat.le_refl n)
  constructor
  · rintro ⟨d,hd,hv,hi⟩
    cases d with
    | zero => omega
    | succ k =>
      have hv' : run n 2 k = 2 := by rw [shift hu] at hv; exact hv
      have hl : run n n k < n+k := by
        cases k with
        | zero => omega
        | succ i => rw [run]; exact Nat.mod_lt _ (by omega)
      have hb : ¬ MirrorAt n 2 k := by
        unfold MirrorAt; rw [he]; omega
      obtain ⟨i,hik,_,hc⟩ := first_mirror_break hn (by decide) hn hb
      have hi' : run n 2 (i+1) ≤ 2 := by
        rcases hc with ⟨_,h,_⟩|⟨_,⟨_,h,_⟩|⟨_,h,_⟩⟩ <;> omega
      have hik' : i+1 = k := by
        apply Classical.byContradiction
        intro hne
        have hh := hi (i+1+1) (by omega) (by omega)
        rw [shift hu] at hh
        exact False.elim (Nat.not_lt_of_le hi' hh)
      rw [hik',he] at hc
      refine ⟨k,(low k).mpr (by omega),?_⟩
      intro h
      have hne := (high k).mp h
      rcases hc with ⟨_,h',_⟩|⟨_,⟨_,h',_⟩|⟨_,_,h'⟩⟩ <;> omega
  · rintro ⟨k,hk,hk'⟩
    have hl := (low k).mp hk
    have hh : run n n k = 0 := Classical.byContradiction fun h => hk' ((high k).mpr h)
    have hb : ¬ MirrorAt n 2 k := by
      have := run_le_layer hn k
      unfold MirrorAt; rw [he]; omega
    have hlive : ∀ i, i ≤ k → run n 2 i ≠ 0 :=
      fun i hi h => hl (zero_at_of_dies_of_le h hi)
    have sep : ∀ i, i ≤ k → run n 2 i ≠ run n n i := by
      intro i hi heq
      have ht := tail_eq n 2 n i heq (k-i)
      rw [show i+(k-i)=k by omega] at ht; omega
    obtain ⟨i,hik,hmi,hc⟩ := first_mirror_break hn (by decide) hn hb
    rw [he] at hc
    have hz := hlive (i+1) hik
    have hd := sep (i+1) hik
    have htwo : run n 2 (i+1) = 2 := by
      rcases hc with ⟨_,h1,h2⟩|⟨_,⟨_,h',_⟩|⟨_,h',_⟩⟩ <;> omega
    refine ⟨i+1+1,by omega,by rw [shift hu]; exact htwo,?_⟩
    intro d hd2 hdi
    cases d with
    | zero => omega
    | succ j =>
      rw [shift hu]
      have hmj : MirrorAt n 2 j := by
        apply Classical.byContradiction
        intro hbreak
        have hc' := mirror_pair_collapse hn (by decide) hn hbreak
        rw [he] at hc'
        have hzero : run n n j = 0 :=
          (hc'.resolve_left (hlive j (by omega))).resolve_right (sep j (by omega))
        have hi0 := zero_at_of_dies_of_le (d := i) hzero (by omega)
        have hi2 := run_le_layer hn i
        unfold MirrorAt at hmi
        rw [he] at hmi
        omega
      have hs : run n n j < n+j := by
        cases j with
        | zero => omega
        | succ v => rw [run]; exact Nat.mod_lt _ (by omega)
      unfold MirrorAt at hmj
      rw [he] at hmj
      change 3 ≤ run n 2 j
      omega

/-- A square history is equivalent to a surviving coefficient system and a unit entry
at the single rightmost possible seed layer s. -/
theorem history_iff {s u : Nat} (hs : s ≤ u) :
    (∃ t x, t ≤ s ∧ x ≤ t ∧ run t x (u-t) = 1) ↔
    ∃ y, 1 ≤ y ∧ y ≤ s ∧ Compatible s y (u-s) ∧ unitBit s y (u-s) = 1 := by
  constructor
  · rintro ⟨t,x,ht,hx,hu⟩
    let y := run t x (s-t)
    have he : t+(s-t)=s := by omega
    have hyr : run s y (u-s) = 1 := by
      rw [show u-t = (s-t)+(u-s) by omega,run_add,he] at hu
      exact hu
    have hy : 1 ≤ y := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,run_zero] at hyr
      omega
    have hys : y ≤ s := by
      have := run_le_layer hx (s-t)
      unfold y; omega
    refine ⟨y,hy,hys,(compatible_iff hy hys _).mpr (by omega),?_⟩
    have ht' := top_or_zero hy hys (u-s)
    rw [unit_bit hy hys,if_pos (by omega : top s y (u-s) = 1)]
  · rintro ⟨y,hy,hys,hc,hb⟩
    have hn := (compatible_iff hy hys _).mp hc
    have he := top_or_zero hy hys (u-s)
    rw [unit_bit hy hys] at hb
    refine ⟨s,y,by omega,hys,?_⟩
    split at hb <;> omega

theorem band_exclusion {s a u : Nat} (hsa : s ≤ a) (hau : a ≤ u)
    (hdead : ∀ y, 1 ≤ y → y ≤ s → run s y (a-s) = 0) :
    ¬ ∃ t x, t ≤ s ∧ x ≤ t ∧ run t x (u-t) = 1 := by
  intro h
  obtain ⟨y,hy,hys,hc,_⟩ := (history_iff (by omega : s ≤ u)).mp h
  exact (compatible_iff hy hys (u-s)).mp hc
    (zero_at_of_dies_of_le (hdead y hy hys) (by omega))

/-- Both the history test and the forward race use just the same two coefficient columns.
For the square-root cutoff, use s = floor(sqrt u). -/
theorem probe_test {f : Nat → Nat} {u : Nat} (hu : 16 ≤ u) (hf : 2*f u ≤ u) :
    Probe f u ↔ DiagonalFirst u ∧
      ∃ y, 1 ≤ y ∧ y ≤ f u ∧ Compatible (f u) y (u-f u) ∧
        unitBit (f u) y (u-f u) = 1 := by
  rw [← history_iff (by omega : f u ≤ u),← twoFirst_iff (by omega : 2 ≤ u)]
  constructor
  · rintro ⟨_,_,ht,t,x,hf',_,hx,hr⟩
    exact ⟨ht,t,x,hf',hx,hr⟩
  · rintro ⟨ht,t,x,hf',hx,hr⟩
    have hm := RumorH1.SmallHit.unit_layer_mod16 hx (by omega : 4 ≤ u-t) hr
    rw [show t+(u-t)=u by omega] at hm
    exact ⟨⟨hu,t,x,by omega,hx,hr⟩,hm,ht,t,x,hf',by omega,hx,hr⟩

/-- Every possible square history below (s+1)^2 restarts at s. -/
theorem square_exclusion {s a u : Nat} (hsa : s ≤ a) (hau : a ≤ u)
    (hu : u < (s+1)^2) (hdead : ∀ y, 1 ≤ y → y ≤ s → run s y (a-s) = 0) :
    ¬ ∃ t x, t^2 ≤ u ∧ x ≤ t ∧ run t x (u-t) = 1 := by
  rintro ⟨t,x,ht,hx,hr⟩
  have hts : t ≤ s := by
    apply Classical.byContradiction
    intro hn
    have hh := Nat.mul_le_mul (by omega : s+1 ≤ t) (by omega : s+1 ≤ t)
    rw [Nat.pow_two] at hu ht
    omega
  exact band_exclusion hsa hau hdead ⟨t,x,hts,hx,hr⟩

end RumorH1.SquareBand
