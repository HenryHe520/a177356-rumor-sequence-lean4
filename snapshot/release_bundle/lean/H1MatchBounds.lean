import H1Sharp

/-!
# A177356 H1 — round 6: matching-length bounds on one orbit

This file connects the two-startpoint theorem `RumorH1.Dyadic.dyadic_target`
to same-orbit matching lengths and combines it with the sharpness family from
`H1Sharp.lean`.
-/
namespace RumorH1.MatchBounds
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.Sharp

/-- Elementary: `a ≤ 2^a`. -/
theorem le_two_pow : ∀ a : Nat, a ≤ 2^a := by
  intro a
  induction a with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2^n := Nat.one_le_two_pow
    omega

/-- A genuine same-orbit match of length `2h` at dyadic lag `p=2^a` is
impossible under the size bound, provided the state at the shifted start is
still positive. -/
theorem same_orbit_no_two_h {u x p a h : Nat} (hp : p = 2^a)
    (hx0 : 0 < x) (hxu : x ≤ u) (hpos : 0 < run u x p)
    (hh : 0 < h) (hbound : u + p + 2*h + 1 < 2^h) :
    bits u x (2*h) ≠ bits (u+p) (run u x p) (2*h) := by
  intro hmatch
  -- positivity after `a` steps follows from positivity after `p` steps
  have hap : a ≤ p := by
    rw [hp]
    exact le_two_pow a
  have hposA : 0 < run u x a := by
    apply Classical.byContradiction
    intro hnot
    have ha0 : run u x a = 0 := by omega
    have hsplit : p = a + (p-a) := by omega
    have hzero : run u x p = 0 := by
      rw [hsplit, run_add, ha0, run_zero]
    omega
  have hypos : 0 < run u x p := hpos
  have hyle : run u x p ≤ u+p := run_le_layer hxu p
  have hyle' : run u x p ≤ u + 2^a := by
    have hub : u+p = u+2^a := by rw [hp]
    rwa [hub] at hyle
  have hbound' : u + 2^a + 2*h + 1 < 2^h := by
    rw [← hp]; exact hbound
  have hmatch' : bits u x (2*h) = bits (u + 2^a) (run u x p) (2*h) := by
    rw [← hp]; exact hmatch
  exact dyadic_target u x (run u x p) a h hx0 hxu hypos hyle' hh hbound' hposA hmatch'

/-- **Same-orbit upper bound.** If two same-orbit pieces at lag `p=2^a`
(one starting at layer `u`, residue `x`; the other at `u+p`, residue
`run u x p > 0`) match for `L` bits and `2^h > u+p+L+1`, then `L < 2h`
(equivalently `L ≤ 2h-1`). -/
theorem same_orbit_length_upper {u x p a h L : Nat} (hp : p = 2^a)
    (hx0 : 0 < x) (hxu : x ≤ u) (hpos : 0 < run u x p) (hh : 0 < h)
    (hmatch : bits u x L = bits (u+p) (run u x p) L)
    (hsize : u + p + L + 1 < 2^h) :
    L < 2*h := by
  apply Classical.byContradiction
  intro hnot
  have hL : 2*h ≤ L := by omega
  have hprefix : bits u x (2*h) = bits (u+p) (run u x p) (2*h) :=
    bits_prefix_eq hL hmatch
  have hbound : u + p + 2*h + 1 < 2^h := by omega
  exact same_orbit_no_two_h hp hx0 hxu hpos hh hbound hprefix

/-- **Unified sharp-bounds statement.**
* First conjunct: the universal same-orbit dyadic upper bound `L<2h`
  whenever `2^h>H+1`, `H=u+p+L`, `p=2^a`, no zero padding and the first
  state after the shift is positive.
* Second conjunct: for every `k≥1` there is a genuine same-orbit family
  witness (from `H1Sharp.approach_two`) attaining `k(2h-L)<h`, i.e. the
  ratio `L/h` approaches 2 from below along varying starting points.
-/
theorem sharp_match_bounds :
    (∀ (u x p a h L : Nat), p = 2^a → 0 < x → x ≤ u →
      0 < run u x p → 0 < h →
      bits u x L = bits (u+p) (run u x p) L →
      u + p + L + 1 < 2^h → L < 2*h) ∧
    (∀ k : Nat, 1 ≤ k → ∃ a : Nat, 5 ≤ a ∧
      (let p := 2^a
       let u := start p
       let L := 2*p-1
       let h := p+a+2
       let H := u+p+L
       2*p ≤ u ∧ MatchAt u (2*p) p L ∧ ¬ MatchAt u (2*p) p (L+1) ∧
         0 < run u (2*p) (p+(p+p)) ∧
         2^(h-1) = H+1 ∧ H+1 < 2^h ∧ k*(2*h-L) < h)) := by
  constructor
  · intro u x p a h L hp hx0 hxu hpos hh hmatch hsize
    exact same_orbit_length_upper hp hx0 hxu hpos hh hmatch hsize
  · intro k hk
    exact approach_two k hk

end RumorH1.MatchBounds
