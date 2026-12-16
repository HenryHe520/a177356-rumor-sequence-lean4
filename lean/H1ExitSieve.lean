import H1ExitGraph

/-!
# A177356 H1 — round 20: the exit sieve and its block bound

This file defines the sieve `Kept` and proves that a counterexample can
always be found among kept vertices, together with the injection of every
dyadic block of kept vertices into `{1, ..., N-1}`.
-/
namespace RumorH1.ExitSieve
open RumorH1 RumorH1.Dyadic RumorH1.ExitRecurrence RumorH1.ExitGraph

def Vertex (t x : Nat) : Prop :=
  10 ≤ t ∧ 1 ≤ x ∧ x ≤ t ∧ ExitAt t x 0

def Prior (u y t x : Nat) : Prop :=
  u < t ∨ (u = t ∧ y < x)

def posAt (A t x : Nat) : Nat := run t x (A - t)

def Source (t x : Nat) : Prop :=
  Vertex t x ∧
    ¬ ∃ u D y, 10 ≤ u ∧ 0 < D ∧ t = u + D ∧ Edge u D x y

def Kept (t x : Nat) : Prop :=
  Vertex t x ∧ 0 < posAt (2*t) t x ∧
  ∀ u y, Vertex u y → Prior u y t x →
    posAt (2*t) u y ≠ posAt (2*t) t x

def AllDie : Prop := ∀ t x : Nat, 1 ≤ x → x ≤ t → Dies t x

private theorem digit_restart_sieve (u x k n : Nat) :
    digit (u + k) (run u x k) n = digit u x (k + n) := by
  unfold digit
  have hidx : (u + k) + n = u + (k + n) := by omega
  rw [hidx, run_add u x k n]

private theorem exitAt_shift {u x k : Nat} (h : ExitAt u x k) :
    ExitAt (u + k) (run u x k) 0 := by
  unfold ExitAt at h ⊢
  rcases h with ⟨h01, h12, r, hr, hne⟩
  have hrw0 : k + (0 + r) = k + r := by omega
  have hrw3 : k + (3 + r) = k + 3 + r := by omega
  refine ⟨?_, ?_, r, hr, ?_⟩
  · rw [digit_restart_sieve u x k 0, digit_restart_sieve u x k 1]
    simpa using h01
  · rw [digit_restart_sieve u x k 1, digit_restart_sieve u x k 2]
    simpa using h12
  · simp only [Nat.zero_add]
    rw [digit_restart_sieve u x k r, digit_restart_sieve u x k (3 + r)]
    simpa [hrw0, hrw3] using hne

theorem meet_persists {u y t x A B : Nat}
    (hu : u ≤ A) (ht : t ≤ A) (hab : A ≤ B)
    (he : posAt A u y = posAt A t x) :
    posAt B u y = posAt B t x := by
  have hBu : B - u = (A - u) + (B - A) := by omega
  have hBt : B - t = (A - t) + (B - A) := by omega
  have huA : u + (A - u) = A := by omega
  have htA : t + (A - t) = A := by omega
  unfold posAt at he ⊢
  rw [hBu, run_add u y (A - u) (B - A), huA]
  rw [hBt, run_add t x (A - t) (B - A), htA]
  rw [← he]

theorem dies_iff_of_meet {u y t x A : Nat}
    (hu : u ≤ A) (ht : t ≤ A)
    (he : posAt A u y = posAt A t x) :
    Dies u y ↔ Dies t x := by
  constructor
  · rintro ⟨d, hd⟩
    have hpers := meet_persists (A := A) (B := A + d) hu ht (by omega) he
    have hzero_u : posAt (A + d) u y = 0 := by
      unfold posAt
      have hsub : A + d - u = (A - u) + d := by omega
      rw [hsub]
      exact zero_at_of_dies_of_le hd (by omega)
    have hzero_t : posAt (A + d) t x = 0 := by
      rw [← hpers]
      exact hzero_u
    refine ⟨A + d - t, ?_⟩
    simpa [posAt] using hzero_t
  · rintro ⟨d, hd⟩
    have hpers := meet_persists (A := A) (B := A + d) hu ht (by omega) he
    have hzero_t : posAt (A + d) t x = 0 := by
      unfold posAt
      have hsub : A + d - t = (A - t) + d := by omega
      rw [hsub]
      exact zero_at_of_dies_of_le hd (by omega)
    have hzero_u : posAt (A + d) u y = 0 := by
      rw [hpers]
      exact hzero_t
    refine ⟨A + d - u, ?_⟩
    simpa [posAt] using hzero_u

theorem kept_is_source {t x : Nat} (h : Kept t x) : Source t x := by
  rcases h with ⟨hV, hpos, hnone⟩
  refine ⟨hV, ?_⟩
  rintro ⟨u, D, y, hu10, hDpos, htEq, hEdge⟩
  rcases hEdge with ⟨hy1, hyu, hrun, hAdj⟩
  have hVuy : Vertex u y := ⟨hu10, hy1, hyu, hAdj.2.1⟩
  have hprior : Prior u y t x := Or.inl (by omega)
  have hAt : posAt t u y = posAt t t x := by
    unfold posAt
    have htu : t - u = D := by omega
    have htt : t - t = 0 := by omega
    rw [htu, htt, hrun]
    rfl
  have hmeet := meet_persists (u := u) (y := y) (t := t) (x := x)
    (A := t) (B := 2*t) (by omega) (by omega) (by omega) hAt
  exact hnone u y hVuy hprior hmeet

private theorem exists_minimal_le {P : Nat → Prop} {M : Nat}
    (h : ∃ k, k ≤ M ∧ P k) :
    ∃ k, k ≤ M ∧ P k ∧ ∀ t, t < k → P t → False := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases hlt : ∃ k, k < M ∧ P k
    · rcases hlt with ⟨k, hkM, hPk⟩
      rcases ih k hkM ⟨k, Nat.le_refl k, hPk⟩ with
        ⟨m, hmk, hPm, hmin⟩
      exact ⟨m, by omega, hPm, fun t ht hPt => hmin t ht hPt⟩
    · rcases h with ⟨k, hkM, hPk⟩
      have hkEq : k = M := by
        have hnot : ¬ k < M := fun hklt => hlt ⟨k, hklt, hPk⟩
        omega
      subst k
      exact ⟨M, Nat.le_refl M, hPk,
        fun t ht hPt => hlt ⟨t, ht, hPt⟩⟩

private theorem minimal_bad_vertex
    (hex : ∃ t x, Vertex t x ∧ ¬ Dies t x) :
    ∃ t x, Vertex t x ∧ ¬ Dies t x ∧
      ∀ u y, Vertex u y → Prior u y t x → Dies u y := by
  rcases hex with ⟨t0, x0, hbad0⟩
  have hexT : ∃ t, t ≤ t0 ∧ ∃ x, Vertex t x ∧ ¬ Dies t x :=
    ⟨t0, Nat.le_refl t0, x0, hbad0⟩
  rcases exists_minimal_le
      (P := fun t => ∃ x, Vertex t x ∧ ¬ Dies t x) hexT with
    ⟨t, ht_le, hExT, htmin⟩
  rcases hExT with ⟨x0, hbadx0⟩
  have hexX : ∃ x, x ≤ x0 ∧ Vertex t x ∧ ¬ Dies t x :=
    ⟨x0, Nat.le_refl x0, hbadx0⟩
  rcases exists_minimal_le
      (P := fun x => Vertex t x ∧ ¬ Dies t x) hexX with
    ⟨x, hx_le, hbadx, hxmin⟩
  refine ⟨t, x, hbadx.1, hbadx.2, ?_⟩
  intro u y hVuy hprior
  apply Classical.byContradiction
  intro hndies_u
  have hbadu : Vertex u y ∧ ¬ Dies u y := ⟨hVuy, hndies_u⟩
  rcases hprior with hult | ⟨hueq, hylt⟩
  · exact htmin u hult ⟨y, hbadu⟩
  · subst u
    exact hxmin y hylt hbadu

theorem h1_iff_kept :
    AllDie ↔ ∀ t x, Kept t x → Dies t x := by
  constructor
  · intro hAll t x hk
    exact hAll t x hk.1.2.1 hk.1.2.2.1
  · intro hKept
    apply Classical.byContradiction
    intro hnotAll
    have hexLegal : ∃ t x, 1 ≤ x ∧ x ≤ t ∧ ¬ Dies t x := by
      apply Classical.byContradiction
      intro hno
      apply hnotAll
      intro t x hx1 hxt
      apply Classical.byContradiction
      intro hnd
      exact hno ⟨t, x, hx1, hxt, hnd⟩
    rcases hexLegal with ⟨t0, x0, hx01, hx0t, hnd0⟩
    have hiff := dies_iff_eventually_no_exit (u := t0) (x := x0) hx01 hx0t
    have hnotEv : ¬ ∃ s, ∀ j, s ≤ j → ¬ ExitAt t0 x0 j :=
      fun hs => hnd0 (hiff.mpr hs)
    have hexE : ∃ j, t0 + 10 ≤ j ∧ ExitAt t0 x0 j := by
      apply Classical.byContradiction
      intro hno
      apply hnotEv
      refine ⟨t0 + 10, ?_⟩
      intro j hj hE
      exact hno ⟨j, hj, hE⟩
    rcases hexE with ⟨j0, hjge, hEj⟩
    let T := t0 + j0
    let z := run t0 x0 j0
    have hzneq : z ≠ 0 := by
      intro hz
      exact hnd0 ⟨j0, hz⟩
    have hV : Vertex T z := by
      refine ⟨?_, by omega, ?_, ?_⟩
      · dsimp only [T]
        omega
      · have hzle := run_le_layer hx0t j0
        dsimp only [T, z]
        exact hzle
      · exact exitAt_shift hEj
    have hndT : ¬ Dies T z := by
      rintro ⟨k, hk⟩
      apply hnd0
      refine ⟨j0 + k, ?_⟩
      rw [run_add t0 x0 j0 k]
      exact hk
    rcases minimal_bad_vertex ⟨T, z, hV, hndT⟩ with
      ⟨t, x, hVt, hndt, hpriorDies⟩
    have hpos : 0 < posAt (2*t) t x := by
      apply Nat.pos_of_ne_zero
      intro hzero
      exact hndt ⟨2*t - t, hzero⟩
    have hnone : ∀ u y, Vertex u y → Prior u y t x →
        posAt (2*t) u y ≠ posAt (2*t) t x := by
      intro u y hVuy hprior heq
      have hdies_u : Dies u y := hpriorDies u y hVuy hprior
      have hu_le : u ≤ 2*t := by
        rcases hprior with hlt | ⟨hueq, _⟩
        · omega
        · omega
      have hsame : Dies u y ↔ Dies t x :=
        dies_iff_of_meet (u := u) (y := y) (t := t) (x := x) (A := 2*t)
          hu_le (by omega) heq
      exact hndt (hsame.mp hdies_u)
    have hkept : Kept t x := ⟨hVt, hpos, hnone⟩
    exact hndt (hKept t x hkept)

theorem h1_iff_source :
    AllDie ↔ ∀ t x, Source t x → Dies t x := by
  constructor
  · intro hAll t x hS
    exact hAll t x hS.1.2.1 hS.1.2.2.1
  · intro hSource
    apply h1_iff_kept.mpr
    intro t x hk
    exact hSource t x (kept_is_source hk)

private theorem two_mul_mod_two_mul_even (u N : Nat) :
    ∃ s, (2*u) % (2*N) = 2*s := by
  let q := (2*u) / (2*N)
  let r := (2*u) % (2*N)
  have hdm : (2*N) * q + r = 2*u := Nat.div_add_mod (2*u) (2*N)
  rw [Nat.mul_assoc 2 N q] at hdm
  have hr : r = 2 * (u - N*q) := by omega
  exact ⟨u - N*q, hr⟩

theorem kept_block_range {N t x : Nat} (hn : N ≤ t) (ht : t < 2*N)
    (hk : Kept t x) :
    ∃ r, 1 ≤ r ∧ r < N ∧ posAt (2*N) t x = 2*r := by
  rcases hk with ⟨hV, hpos, hno⟩
  rcases hV with ⟨ht10, hx1, hxt, hE⟩
  have hNpos : 0 < N := by omega
  have hposN : 0 < posAt (2*N) t x := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hzeroRun : run t x (2*N - t) = 0 := hzero
    have hle : 2*N - t ≤ t := by omega
    have hzero_t : run t x t = 0 := zero_at_of_dies_of_le hzeroRun hle
    have hpos2t0 : posAt (2*t) t x = 0 := by
      unfold posAt
      have hidx : 2*t - t = t := by omega
      rw [hidx]
      exact hzero_t
    omega
  let d := 2*N - t
  have hdpos : 0 < d := by dsimp only [d]; omega
  have hrunEq : posAt (2*N) t x = (2*run t x (d - 1)) % (2*N) := by
    unfold posAt
    have hd' : 2*N - t = (d - 1) + 1 := by dsimp only [d]; omega
    rw [hd']
    change (2 * run t x (d - 1)) % (t + (d - 1) + 1) =
      (2 * run t x (d - 1)) % (2*N)
    have hidx : t + (d - 1) + 1 = 2*N := by dsimp only [d]; omega
    rw [hidx]
  rcases two_mul_mod_two_mul_even (run t x (d - 1)) N with ⟨s, hs⟩
  refine ⟨s, ?_, ?_, hrunEq.trans hs⟩
  · have hposr : 0 < 2*s := by
      rw [← hs, ← hrunEq]
      exact hposN
    omega
  · have hrlt : 2*s < 2*N := by
      rw [← hs]
      exact Nat.mod_lt _ (by omega)
    omega

theorem kept_block_injective {N t x u y : Nat}
    (ht : N ≤ t) (ht' : t < 2*N) (hu : N ≤ u) (hu' : u < 2*N)
    (hk : Kept t x) (hl : Kept u y)
    (he : posAt (2*N) t x = posAt (2*N) u y) :
    t = u ∧ x = y := by
  by_cases htu : t < u
  · exfalso
    have hprior : Prior t x u y := Or.inl htu
    have hmeet := meet_persists (u := t) (y := x) (t := u) (x := y)
      (A := 2*N) (B := 2*u) (by omega) (by omega) (by omega) he
    exact hl.2.2 t x hk.1 hprior hmeet
  · by_cases hut : u < t
    · exfalso
      have hprior : Prior u y t x := Or.inl hut
      have hmeet := meet_persists (u := u) (y := y) (t := t) (x := x)
        (A := 2*N) (B := 2*t) (by omega) (by omega) (by omega) he.symm
      exact hk.2.2 u y hl.1 hprior hmeet
    · have hteq : t = u := by omega
      subst u
      by_cases hxy : x < y
      · exfalso
        have hprior : Prior t x t y := Or.inr ⟨rfl, hxy⟩
        have hmeet := meet_persists (u := t) (y := x) (t := t) (x := y)
          (A := 2*N) (B := 2*t) (by omega) (by omega) (by omega) he
        exact hl.2.2 t x hk.1 hprior hmeet
      · by_cases hyx : y < x
        · exfalso
          have hprior : Prior t y t x := Or.inr ⟨rfl, hyx⟩
          have hmeet := meet_persists (u := t) (y := x) (t := t) (x := y)
            (A := 2*N) (B := 2*t) (by omega) (by omega) (by omega) he
          exact hk.2.2 t y hl.1 hprior hmeet.symm
        · exact ⟨rfl, by omega⟩

end RumorH1.ExitSieve
