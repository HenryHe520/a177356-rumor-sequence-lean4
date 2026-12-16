import H1LayerPack

/-!
# Observation sets and fixed-cohort reductions

This module formalizes the observation set `K`, the formal-small-hit
condition `ObsWord`, and the fixed cohort `D` from report v2, Sections 8.3
and 10.1.
-/
namespace RumorH1.Observe
open RumorH1 RumorH1.Dyadic RumorH1.Bits RumorH1.Four RumorH1.ExitSieve
  RumorH1.SmallHit RumorH1.FirstHit RumorH1.LayerPack

def Dyadic (N : Nat) : Prop := ∃ n, 1 ≤ n ∧ N = 2^n

/-- Positive states at layer `2N` reachable from seeds `1 ≤ y ≤ N` at layer `N`. -/
def K (N r : Nat) : Prop :=
  0 < r ∧ ∃ y, 1 ≤ y ∧ y ≤ N ∧ run N y N = r

/-- Condition W: formal small hits from every member of every dyadic `K N`. -/
def ObsWordOn (S : Nat → Prop) : Prop :=
  ∀ N r, Dyadic N → 2 ≤ N → S N → K N r →
    ∃ d r', Raw (2*N) r d r'

def ObsWord : Prop := ObsWordOn (fun _ => True)

def UnboundedDyadic (S : Nat → Prop) : Prop :=
  ∀ B, ∃ N, B ≤ N ∧ Dyadic N ∧ S N

theorem unbounded_true : UnboundedDyadic (fun _ => True) := by
  intro B
  refine ⟨2^(B+1), ?_, ⟨B+1, by omega, rfl⟩, trivial⟩
  have hB : B < 2^B := Nat.lt_two_pow_self
  have hle : 2^B ≤ 2^(B+1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  omega

private theorem raw_zero_of_dies {A r k : Nat} (hr : r ≤ A) (hk : 1 ≤ k)
    (hz : run A r k = 0) : Raw A r k 0 := by
  refine ⟨hk, by decide, bits A r k, ?_, bits_length A r k, ?_⟩
  · intro q hq
    exact bits_mem hr k q hq
  have haff := run_affine A r k hr
  rw [hz, Nat.zero_add] at haff
  rw [Nat.mul_comm (Cw (bits A r k)) A] at haff
  omega

private theorem all_dies_common_time {A : Nat} {L : List Nat}
    (h : ∀ x ∈ L, Dies A x) : ∃ T, ∀ x ∈ L, run A x T = 0 := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    have ha : Dies A a := h a (by simp)
    have hL : ∀ x ∈ L, Dies A x := by
      intro x hx
      exact h x (by simp [hx])
    obtain ⟨ta, hta⟩ := ha
    obtain ⟨tL, htL⟩ := ih hL
    refine ⟨max ta tL, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxL
    · exact zero_at_of_dies_of_le hta (Nat.le_max_left _ _)
    · exact zero_at_of_dies_of_le (htL x hxL) (Nat.le_max_right _ _)

private theorem step_eventually_large (N T : Nat) (hN : 2 ≤ N) :
    T ≤ 2^(T+2) * N - N := by
  have hT : T < 2^T := Nat.lt_two_pow_self
  have hpow : 2^T ≤ 2^(T+2) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hX : T + 1 ≤ 2^(T+2) := by omega
  have hsub : (2^(T+2) - 1) * N = 2^(T+2) * N - N := by
    rw [Nat.sub_mul, Nat.one_mul]
  have hle1 : 2^(T+2) - 1 ≤ (2^(T+2) - 1) * N := by
    have := Nat.mul_le_mul_left (2^(T+2) - 1) (by omega : 1 ≤ N)
    simpa using this
  omega

theorem allDie_iff_obsWordOn_and_longUnitDies (S : Nat → Prop)
    (hS : UnboundedDyadic S) :
    AllDie ↔ ObsWordOn S ∧ LongUnitDies := by
  constructor
  · intro hAll
    refine ⟨?_, ?_⟩
    · intro N r hDia hN2 _ hK
      rcases hK with ⟨hrpos, y, hy1, hyN, hyr⟩
      have hrle : r ≤ 2*N := by
        rw [← hyr]
        have hle := run_le_layer (t := N) (x := y) hyN N
        omega
      obtain ⟨k, hk0⟩ := hAll (2*N) r (by omega) hrle
      have hk1 : 1 ≤ k := by
        apply Classical.byContradiction
        intro hk
        have hkzero : k = 0 := by omega
        subst k
        simp [run] at hk0
        omega
      exact ⟨k, 0, raw_zero_of_dies hrle hk1 hk0⟩
    · intro S hSunit
      exact hAll S 1 (by decide) (by have hS16 := hSunit.1; omega)
  · rintro ⟨hObs, hLong⟩ t x hx1 hxt
    apply Classical.byContradiction
    intro hnot
    obtain ⟨N, hNge, hDia, hSN⟩ := hS (t + 8)
    have hN8 : 8 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    have hNt : t ≤ N := by omega
    let y := run t x (N - t)
    have hNt_sum : t + (N - t) = N := by omega
    have hypos : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hy0
      exact hnot ⟨N - t, hy0⟩
    have hy1 : 1 ≤ y := hypos
    have hyN : y ≤ N := by
      dsimp only [y]
      have hle := run_le_layer hxt (N - t)
      omega
    let r := run N y N
    have hrpos : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro hr0
      apply hnot
      refine ⟨(N - t) + N, ?_⟩
      rw [run_add t x (N - t) N, hNt_sum]
      exact hr0
    have hrle : r ≤ 2*N := by
      dsimp only [r]
      have hle := run_le_layer hyN N
      omega
    have hK : K N r := ⟨hrpos, y, hy1, hyN, rfl⟩
    obtain ⟨d, r', hRaw⟩ := hObs N r hDia hN2 hSN hK
    obtain ⟨i, hi1, _, hi_le_one⟩ :=
      raw_forces_small (A := 2*N) (y := r) (by omega) hrle hRaw
    have hval_ne : run (2*N) r i ≠ 0 := by
      intro hz
      apply hnot
      have hstep1 : run t x ((N - t) + (N + i)) = run N y (N + i) := by
        rw [run_add t x (N - t) (N + i), hNt_sum]
      have hstep2 : run N y (N + i) = run (2*N) r i := by
        have h := run_add N y N i
        have hNN : N + N = 2*N := by omega
        dsimp only [r]
        rw [h, hNN]
      have hzorig : run t x ((N - t) + (N + i)) = 0 := by
        rw [hstep1, hstep2]
        exact hz
      exact ⟨(N - t) + (N + i), hzorig⟩
    have hone : run (2*N) r i = 1 := by omega
    let Sval := 2*N + i
    have hstep1 : run t x ((N - t) + (N + i)) = run N y (N + i) := by
      rw [run_add t x (N - t) (N + i), hNt_sum]
    have hstep2 : run N y (N + i) = run (2*N) r i := by
      have h := run_add N y N i
      have hNN : N + N = 2*N := by omega
      dsimp only [r]
      rw [h, hNN]
    have hSrun : run t x (Sval - t) = 1 := by
      have hsub : Sval - t = (N - t) + (N + i) := by dsimp only [Sval]; omega
      rw [hsub, hstep1, hstep2, hone]
    have hLongUnit : LongUnit Sval := by
      refine ⟨by dsimp only [Sval]; omega, t, x, ?_, hxt, hSrun⟩
      dsimp only [Sval]
      omega
    obtain ⟨k, hk0⟩ := hLong Sval hLongUnit
    apply hnot
    refine ⟨(Sval - t) + k, ?_⟩
    rw [run_add t x (Sval - t) k, show t + (Sval - t) = Sval by omega,
      hSrun, hk0]

theorem allDie_iff_obsWord_and_longUnitDies :
    AllDie ↔ ObsWord ∧ LongUnitDies := by
  have h := allDie_iff_obsWordOn_and_longUnitDies (fun _ => True) unbounded_true
  simpa [ObsWord] using h

theorem theorem_8_2 : AllDie ↔ ObsWord ∧ LongUnitDies :=
  allDie_iff_obsWord_and_longUnitDies

/-- In the conjunction of Theorem 8.2, condition W may be restricted to any
unbounded collection of dyadic observation scales. -/
theorem allDie_iff_obsWord_unbounded :
    ∀ S, UnboundedDyadic S → (AllDie ↔ ObsWordOn S ∧ LongUnitDies) := by
  intro S hS
  exact allDie_iff_obsWordOn_and_longUnitDies S hS

/-! ## The fixed cohort `D N j` -/

/-- Positive states at layer `2^(j+1) N` reached from seeds `1 ≤ y ≤ N`
at layer `N`. This is the fixed cohort of report v2, Section 10.1. -/
def D (N j : Nat) : List Nat :=
  ((((List.range (N+1)).filter (fun y => decide (1 ≤ y))).map
      (fun y => run N y (2^(j+1)*N - N))).filter
        (fun r => decide (0 < r))).eraseDups

theorem mem_D {N j r : Nat} :
    r ∈ D N j ↔ 0 < r ∧ ∃ y, 1 ≤ y ∧ y ≤ N ∧
      run N y (2^(j+1)*N - N) = r := by
  simp only [D, List.mem_eraseDups, List.mem_filter, List.mem_map,
    List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨y, hy, hyr⟩, hpos⟩
    exact ⟨hpos, y, hy.2, by omega, hyr⟩
  · rintro ⟨hpos, y, hy1, hyN, hyr⟩
    exact ⟨⟨y, ⟨by omega, hy1⟩, hyr⟩, hpos⟩

theorem allDie_iff_cohorts_empty :
    AllDie ↔ ∀ n, 1 ≤ n → ∃ j, D (2^n) j = [] := by
  constructor
  · intro hAll n hn
    let N := 2^n
    have hN2 : 2 ≤ N := by
      dsimp only [N]
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      simpa using h
    let seeds := (List.range (N+1)).filter (fun y => decide (1 ≤ y))
    have hseeds : ∀ y ∈ seeds, Dies N y := by
      intro y hy
      simp only [seeds, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hy
      exact hAll N y hy.2 (by omega)
    obtain ⟨T, hT⟩ := all_dies_common_time hseeds
    let j := T + 1
    refine ⟨j, ?_⟩
    have hTle : T ≤ 2^(j+1)*N - N := by
      dsimp only [j]
      have := step_eventually_large N T hN2
      omega
    cases hList : D N j with
    | nil => rfl
    | cons r rs =>
      exfalso
      have hrmem : r ∈ D N j := by
        rw [hList]
        simp
      rw [mem_D] at hrmem
      rcases hrmem with ⟨hrpos, y, hy1, hyN, hyr⟩
      have hyseeds : y ∈ seeds := by
        simp only [seeds, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        omega
      have hzeroT := hT y hyseeds
      have hzeroStep : run N y (2^(j+1)*N - N) = 0 :=
        zero_at_of_dies_of_le hzeroT hTle
      rw [hyr] at hzeroStep
      omega
  · intro hExt t x hx1 hxt
    apply Classical.byContradiction
    intro hnot
    let n := t + 8
    have hn1 : 1 ≤ n := by dsimp only [n]; omega
    let N := 2^n
    have hNbig : t + 8 ≤ N := by
      have hlt : n < 2^n := Nat.lt_two_pow_self
      dsimp only [n, N] at hlt ⊢
      omega
    have hNt : t ≤ N := by omega
    have hN8 : 8 ≤ N := by omega
    obtain ⟨j, hDj⟩ := hExt n hn1
    have hDj' : D N j = [] := by
      simpa only [N] using hDj
    let y := run t x (N - t)
    have hypos : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hy0
      exact hnot ⟨N - t, hy0⟩
    have hy1 : 1 ≤ y := hypos
    have hyN : y ≤ N := by
      dsimp only [y]
      have hle := run_le_layer hxt (N - t)
      omega
    let r := run N y (2^(j+1)*N - N)
    have hrpos : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro hr0
      apply hnot
      refine ⟨(N - t) + (2^(j+1)*N - N), ?_⟩
      rw [run_add t x (N - t) (2^(j+1)*N - N),
        show t + (N - t) = N by omega]
      exact hr0
    have hrmem : r ∈ D N j :=
      mem_D.mpr ⟨hrpos, y, hy1, hyN, rfl⟩
    rw [hDj'] at hrmem
    simp at hrmem

theorem section_10_1 :
    AllDie ↔ ∀ n, 1 ≤ n → ∃ j, D (2^n) j = [] :=
  allDie_iff_cohorts_empty

end RumorH1.Observe
