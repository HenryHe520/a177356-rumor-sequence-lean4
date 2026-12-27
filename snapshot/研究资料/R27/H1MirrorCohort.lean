import H1Observe

/-!
# A177356 H1 — Round 27, Module 3: Mirror Trichotomy, R5 Equivalence & Cohort Strict Drop

Connects §03's R5 checkpoint-mirror framework to `H1Observe` (`K`, `D`, `AllDie`):
1. Exact mirror step trichotomy (`mirror_step_trichotomy`) and first-break extraction
   (`first_mirror_break`): when `z` and `n + 2 - z` stop summing to `n + k + 2` at layer
   `M = n + k + 1`, either `M` is odd and both coalesce at `(M, 1)`, or `M` is even and
   their states are `{0, 2}` (where `(M, 2)` coincides with step 1 of odd `(M - 1, 1)`).
2. Mirror-pair cohort drop (`mirror_pair_collapse`, `cohort_card_drop_of_mirror_break`,
   `dyadic_cohort_drop_of_mirror_break`): breaking any mirror pair `{z, A + 2 - z}`
   (`2 * z < A + 2`) inside a positive cohort strictly reduces its distinct positive state
   count by at least `1`.
3. Mod-8 / mod-16 obstruction on mirror-zero predecessors (`mirror_zero_pred_mod8`):
   every mirror-zero event `2 * z = M + 2` after at least 3 incoming steps satisfies
   `(M - 1) % 8 ∈ {5, 7}` (`(M - 1) % 16 ∈ {5, 7, 13, 15}`).
4. Global equivalences in `RumorH1`:
   - `allDie_iff_r5`: `AllDie ↔ OddUnitsDie ∧ EvenCheckpointsBreak` (full R5);
   - `allDie_iff_sparse_r5`: restricts mirror-breaking to `r ∈ K N` on unbounded dyadic scales;
   - `allDie_iff_sparse_r5_five_mod16`: simultaneously restricts `OddUnitsDie` to the 5 residue
     classes `{5, 7, 11, 13, 15} mod 16` (`m ≥ 16`), excluding `1, 3, 9 mod 16`.
-/
namespace RumorH1.MirrorCohort
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic
  RumorH1.ExitSieve RumorH1.SmallHit RumorH1.Observe

/-- Two complementary seeds `z` and `n + 2 - z` remain in mirror lock at step `k`. -/
def MirrorAt (n z k : Nat) : Prop :=
  run n z k + run n (n + 2 - z) k = n + k + 2

/-- Every odd layer `m ≥ 3` terminates from unit seed `1` (R5.H1). -/
def OddUnitsDie : Prop :=
  ∀ m : Nat, 3 ≤ m → m % 2 = 1 → Dies m 1

/-- Strengthened unit obligation restricted to the 5 residue classes `{5,7,11,13,15} mod 16`. -/
def OddUnitsFiveMod16 : Prop :=
  ∀ m : Nat, 15 ≤ m →
    (m % 16 = 5 ∨ m % 16 = 7 ∨ m % 16 = 11 ∨ m % 16 = 13 ∨ m % 16 = 15) →
    Dies m 1

/-- Arbitrarily late even checkpoints break all eligible even mirror pairs (R5.H2). -/
def EvenCheckpointsBreak : Prop :=
  ∀ L : Nat, ∃ n, L ≤ n ∧ 4 ≤ n ∧ n % 2 = 0 ∧
    ∀ z, 4 ≤ z → 2 * z < n + 2 → z % 2 = 0 → ∃ k, ¬ MirrorAt n z k

/-- Sparse checkpoint mirror-breaking restricted to `r ∈ K N` on dyadic scales `S`. -/
def SparseMirrorBreakOn (S : Nat → Prop) : Prop :=
  ∀ N r : Nat, Dyadic N → 2 ≤ N → S N → K N r →
    4 ≤ r → 2 * r ≠ 2 * N + 2 → ∃ k, ¬ MirrorAt (2 * N) r k

theorem mirrorAt_zero {n z : Nat} (hz : z ≤ n + 2) : MirrorAt n z 0 := by
  unfold MirrorAt
  simp only [run, Nat.add_zero]
  omega

/-- Exact one-step trichotomy from a mirror-locked state at step `k` (recording `2 * a = M + 2` too). -/
theorem mirror_step_trichotomy {n z k : Nat} (hn : 2 ≤ n)
    (hz2 : 2 ≤ z) (hzn : z ≤ n) (hm : MirrorAt n z k) :
    MirrorAt n z (k + 1) ∨
    ((n + k + 1) % 2 = 1 ∧
      run n z (k + 1) = 1 ∧ run n (n + 2 - z) (k + 1) = 1) ∨
    ((n + k + 1) % 2 = 0 ∧
      ((2 * run n (n + 2 - z) k = (n + k + 1) + 2 ∧
        run n z (k + 1) = 0 ∧ run n (n + 2 - z) (k + 1) = 2) ∨
       (2 * run n z k = (n + k + 1) + 2 ∧
        run n z (k + 1) = 2 ∧ run n (n + 2 - z) (k + 1) = 0))) := by
  let a := run n z k
  let b := run n (n + 2 - z) k
  have ha_le : a ≤ n + k := run_le_layer hzn k
  have hb_le : b ≤ n + k := run_le_layer (by omega : n + 2 - z ≤ n) k
  have hab : a + b = n + k + 2 := hm
  have ha2 : 2 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  let M := n + k + 1
  have hM3 : 3 ≤ M := by dsimp only [M]; omega
  have ha_step : run n z (k + 1) = (2 * a) % M := rfl
  have hb_step : run n (n + 2 - z) (k + 1) = (2 * b) % M := rfl
  by_cases h1 : 2 * a < M
  · left
    unfold MirrorAt
    rw [ha_step, hb_step, Nat.mod_eq_of_lt h1]
    have h2b_ge : M ≤ 2 * b := by dsimp only [M] at h1 ⊢; omega
    have h2b_lt : 2 * b - M < M := by dsimp only [M] at h1 ⊢; omega
    rw [Nat.mod_eq_sub_mod h2b_ge, Nat.mod_eq_of_lt h2b_lt]
    dsimp only [M] at h1 ⊢
    omega
  · by_cases h2 : 2 * a = M
    · right; right
      have h2b : 2 * b = 2 + M := by dsimp only [M] at h2 ⊢; omega
      have h2b' : 2 * b = M + 2 := by omega
      rw [ha_step, hb_step, h2, Nat.mod_self, h2b, add_mod_eq_of_lt (by omega)]
      exact ⟨by dsimp only [M] at h2 ⊢; omega, Or.inl ⟨by dsimp only [M] at h2b ⊢; omega, rfl, rfl⟩⟩
    · by_cases h3 : 2 * a = M + 1
      · right; left
        have h2b : 2 * b = 1 + M := by dsimp only [M] at h3 ⊢; omega
        have h2a' : 2 * a = 1 + M := by omega
        rw [ha_step, hb_step, h2a', h2b, add_mod_eq_of_lt (by omega)]
        exact ⟨by dsimp only [M] at h3 ⊢; omega, rfl, rfl⟩
      · by_cases h4 : 2 * a = M + 2
        · right; right
          have h2b : 2 * b = M := by dsimp only [M] at h4 ⊢; omega
          have h2a' : 2 * a = 2 + M := by omega
          rw [ha_step, hb_step, h2a', h2b, Nat.mod_self, add_mod_eq_of_lt (by omega)]
          exact ⟨by dsimp only [M] at h4 ⊢; omega, Or.inr ⟨by dsimp only [M] at h4 ⊢; omega, rfl, rfl⟩⟩
        · left
          have h2a_ge : M + 3 ≤ 2 * a := by omega
          have h2b_lt : 2 * b < M := by dsimp only [M] at h2a_ge ⊢; omega
          unfold MirrorAt
          rw [ha_step, hb_step, Nat.mod_eq_of_lt h2b_lt,
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by dsimp only [M]; omega)]
          dsimp only [M] at h2a_ge ⊢
          omega

/-- Extracting the exact first step `k + 1 ≤ K` at which `MirrorAt` breaks. -/
theorem first_mirror_break {n z K : Nat} (hn : 2 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n)
    (hbreak : ¬ MirrorAt n z K) :
    ∃ k, k < K ∧ MirrorAt n z k ∧
      (((n + k + 1) % 2 = 1 ∧
        run n z (k + 1) = 1 ∧ run n (n + 2 - z) (k + 1) = 1) ∨
       ((n + k + 1) % 2 = 0 ∧
        ((2 * run n (n + 2 - z) k = (n + k + 1) + 2 ∧
          run n z (k + 1) = 0 ∧ run n (n + 2 - z) (k + 1) = 2) ∨
         (2 * run n z k = (n + k + 1) + 2 ∧
          run n z (k + 1) = 2 ∧ run n (n + 2 - z) (k + 1) = 0)))) := by
  induction K with
  | zero =>
    exact False.elim (hbreak (mirrorAt_zero (by omega)))
  | succ K ih =>
    by_cases hmK : MirrorAt n z K
    · rcases mirror_step_trichotomy hn hz2 hzn hmK with hmK1 | hodd | heven
      · exact False.elim (hbreak hmK1)
      · exact ⟨K, Nat.lt_succ_self K, hmK, Or.inl hodd⟩
      · exact ⟨K, Nat.lt_succ_self K, hmK, Or.inr heven⟩
    · obtain ⟨k, hkK, hmk, hcases⟩ := ih hmK
      exact ⟨k, by omega, hmk, hcases⟩

/-- Once a mirror pair breaks by step `K`, at step `K` either one orbit is `0`
    or both orbits have already coalesced to the exact same state. -/
theorem mirror_pair_collapse {n z K : Nat} (hn : 2 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n)
    (hbreak : ¬ MirrorAt n z K) :
    run n z K = 0 ∨ run n (n + 2 - z) K = 0 ∨
      run n z K = run n (n + 2 - z) K := by
  obtain ⟨k, hkK, _, hcases⟩ := first_mirror_break hn hz2 hzn hbreak
  have hle : k + 1 ≤ K := by omega
  rcases hcases with ⟨_, ha1, hb1⟩ | ⟨_, (⟨_, ha0, _⟩ | ⟨_, _, hb0⟩)⟩
  · right; right
    have hsame : run n z (k + 1) = run n (n + 2 - z) (k + 1) := ha1.trans hb1.symm
    have hEq := tail_eq n z (n + 2 - z) (k + 1) hsame (K - (k + 1))
    rwa [show k + 1 + (K - (k + 1)) = K by omega] at hEq
  · left
    exact zero_at_of_dies_of_le ha0 hle
  · right; left
    exact zero_at_of_dies_of_le hb0 hle

/-! ## Mod-8 Obstruction on Long-History Mirror-Zero Predecessors -/

private theorem two_bits_mod8 {a b r : Nat}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hr : r < 8)
    (hdiv : 8 ∣ (4 * a + 2 * b + 1) * r + (4 * a + 4 * b + 5)) :
    (r + 2) % 8 = 5 ∨ (r + 2) % 8 = 7 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals
    have hr8 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hr8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases hdiv with ⟨q, hq⟩
      omega

/-- Any mirror-zero step `2 * run A y (h - 1) = A + h + 2` after `h ≥ 3` steps
    forces the odd-unit equivalent `M - 1 = A + h - 1` to satisfy `(M - 1) % 8 ∈ {5, 7}`! -/
theorem mirror_zero_pred_mod8 {A y h : Nat} (hy : y ≤ A) (hh : 3 ≤ h)
    (hmz : 2 * run A y (h - 1) = A + h + 2) :
    (A + h - 1) % 8 = 5 ∨ (A + h - 1) % 8 = 7 := by
  let s := h - 3
  let B := A + s
  let v := run A y s
  have hv : v ≤ B := run_le_layer hy s
  have hv2 : run B v 2 = run A y (h - 1) := by
    dsimp only [B, v]
    rw [← run_add A y s 2, show s + 2 = h - 1 by dsimp only [s]; omega]
  have h2v2 : 2 * run B v 2 = B + 5 := by
    rw [hv2, hmz]
    dsimp only [B, s]
    omega
  let a := bit B v
  let b := bit (B + 1) (run B v 1)
  have ha : a = 0 ∨ a = 1 := by unfold a bit; split <;> simp
  have hb : b = 0 ∨ b = 1 := by unfold b bit; split <;> simp
  have hbits : bits B v 2 = [a, b] := rfl
  have hCw : Cw (bits B v 2) = 2 * a + b := by rw [hbits]; simp [Cw]; omega
  have hDw : Dw (bits B v 2) = 2 * a + 2 * b := by rw [hbits]; simp [Dw, Cw]; omega
  have haff := run_affine B v 2 hv
  rw [hCw, hDw] at haff
  have hEq : 8 * v = (4 * a + 2 * b + 1) * B + (4 * a + 4 * b + 5) := by
    have h4 : 2 ^ 2 = 4 := by decide
    rw [h4] at haff
    grind
  let q := B / 8
  let r := B % 8
  have hr : r < 8 := Nat.mod_lt B (by decide)
  have hB : B = 8 * q + r := by
    have := Nat.div_add_mod B 8
    dsimp only [q, r]
    omega
  have hdiv : 8 ∣ (4 * a + 2 * b + 1) * r + (4 * a + 4 * b + 5) := by
    refine ⟨v - (4 * a + 2 * b + 1) * q, ?_⟩
    rw [hB] at hEq
    grind
  have hres := two_bits_mod8 ha hb hr hdiv
  have hmod : (A + h - 1) % 8 = (r + 2) % 8 := by
    have hEqB : A + h - 1 = (r + 2) + q * 8 := by dsimp only [B, s] at hB; omega
    rw [hEqB, Nat.add_mul_mod_self_right]
  rwa [hmod]

/-! ## Strict Cardinality Drop on Deduplicated Positive Cohorts -/

/-- Canonical duplicate-free set representation for finite `Nat` lists. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup (x : Nat) (L : List Nat) : x ∈ dedup L ↔ x ∈ L := by
  induction L generalizing x with
  | nil => simp [dedup]
  | cons a L ih =>
    simp only [dedup, List.mem_cons]
    by_cases h : a ∈ dedup L
    · simp only [h, ↓reduceIte, ih x]
      have ha : a ∈ L := (ih a).mp h
      constructor
      · exact fun hx => Or.inr hx
      · rintro (rfl | hx); exact ha; exact hx
    · simp [h, List.mem_cons, ih x]

theorem dedup_nodup (L : List Nat) : (dedup L).Nodup := by
  induction L with
  | nil => simp [dedup]
  | cons a L ih =>
    simp only [dedup]
    by_cases h : a ∈ dedup L
    · simp [h, ih]
    · simp [h, List.nodup_cons, ih]

private def removeOne (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: removeOne a xs

private theorem removeOne_len {a : Nat} {L : List Nat} (ha : a ∈ L) :
    (removeOne a L).length + 1 = L.length := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [removeOne]
    by_cases h : x = a
    · simp [h]
    · rcases List.mem_cons.mp ha with rfl | hmem
      · exact False.elim (h rfl)
      · simp [h, List.length_cons, ← ih hmem]

private theorem mem_removeOne_of_ne {a y : Nat} {L : List Nat}
    (hy : y ∈ L) (hne : y ≠ a) : y ∈ removeOne a L := by
  induction L with
  | nil => simp at hy
  | cons x xs ih =>
    simp only [removeOne]
    by_cases h : x = a
    · simp only [h, ↓reduceIte]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact False.elim (hne h)
      · exact hmem
    · simp only [h, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (ih hmem)

private theorem nodup_subset_len {L1 L2 : List Nat} (hnd : L1.Nodup)
    (hsub : ∀ x ∈ L1, x ∈ L2) : L1.length ≤ L2.length := by
  induction L1 generalizing L2 with
  | nil => simp
  | cons a L1 ih =>
    obtain ⟨hanot, hnd1⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ L2 := hsub a (by simp)
    have hlen := removeOne_len ha2
    have hih := ih hnd1 (fun x hx =>
      mem_removeOne_of_ne (hsub x (by simp [hx])) (by
        intro he; subst he; exact hanot hx))
    simp only [List.length_cons]
    omega

/-- Exact distinct-element cardinality of any finite `Nat` cohort list (including `H1Observe.D`). -/
def cohortCard (L : List Nat) : Nat := (dedup L).length

/-- **Mirror-Pair Cohort Strict Drop Theorem**:
    For any finite cohort `L` at layer `A ≥ 2` containing a mirror pair `z` and `A + 2 - z`
    with `2 ≤ z` and `2 * z < A + 2`, if their mirror lock breaks by step `K`,
    then the distinct positive descendants of `L` at step `K` have strictly smaller cardinality
    than `L`. -/
theorem cohort_card_drop_of_mirror_break {A z K : Nat} {L : List Nat}
    (hA : 2 ≤ A) (hz2 : 2 ≤ z) (hzlt : 2 * z < A + 2)
    (hzL : z ∈ L) (hmL : A + 2 - z ∈ L) (hbreak : ¬ MirrorAt A z K) :
    cohortCard ((L.map (fun x => run A x K)).filter (fun r => decide (0 < r))) + 1 ≤
      cohortCard L := by
  have hzne : z ≠ A + 2 - z := by omega
  have hzn : z ≤ A := by omega
  have hout_nd : (dedup ((L.map (fun x => run A x K)).filter (fun r => decide (0 < r)))).Nodup :=
    dedup_nodup _
  have hout_mem : ∀ r ∈ dedup ((L.map (fun x => run A x K)).filter (fun r => decide (0 < r))),
      0 < r ∧ ∃ x ∈ L, run A x K = r := by
    intro r hr
    rw [mem_dedup, List.mem_filter, List.mem_map, decide_eq_true_eq] at hr
    obtain ⟨⟨x, hxL, hxr⟩, hrpos⟩ := hr
    exact ⟨hrpos, x, hxL, hxr⟩
  unfold cohortCard
  rcases mirror_pair_collapse hA hz2 hzn hbreak with hz0 | hz'0 | hsame
  · have hsrc_len : (removeOne z (dedup L)).length + 1 = (dedup L).length :=
      removeOne_len ((mem_dedup z L).mpr hzL)
    have hmap_len : ((removeOne z (dedup L)).map (fun x => run A x K)).length =
        (removeOne z (dedup L)).length := List.length_map _
    have hsub : ∀ r ∈ dedup ((L.map (fun x => run A x K)).filter (fun r => decide (0 < r))),
        r ∈ (removeOne z (dedup L)).map (fun x => run A x K) := by
      intro r hr
      obtain ⟨hrpos, x, hxL, rfl⟩ := hout_mem r hr
      have hxne : x ≠ z := by intro heq; subst x; omega
      exact List.mem_map.mpr ⟨x, mem_removeOne_of_ne ((mem_dedup x L).mpr hxL) hxne, rfl⟩
    have hle := nodup_subset_len hout_nd hsub
    omega
  · have hsrc_len : (removeOne (A + 2 - z) (dedup L)).length + 1 = (dedup L).length :=
      removeOne_len ((mem_dedup (A + 2 - z) L).mpr hmL)
    have hmap_len : ((removeOne (A + 2 - z) (dedup L)).map (fun x => run A x K)).length =
        (removeOne (A + 2 - z) (dedup L)).length := List.length_map _
    have hsub : ∀ r ∈ dedup ((L.map (fun x => run A x K)).filter (fun r => decide (0 < r))),
        r ∈ (removeOne (A + 2 - z) (dedup L)).map (fun x => run A x K) := by
      intro r hr
      obtain ⟨hrpos, x, hxL, rfl⟩ := hout_mem r hr
      have hxne : x ≠ A + 2 - z := by intro heq; subst x; omega
      exact List.mem_map.mpr ⟨x, mem_removeOne_of_ne ((mem_dedup x L).mpr hxL) hxne, rfl⟩
    have hle := nodup_subset_len hout_nd hsub
    omega
  · have hsrc_len : (removeOne (A + 2 - z) (dedup L)).length + 1 = (dedup L).length :=
      removeOne_len ((mem_dedup (A + 2 - z) L).mpr hmL)
    have hmap_len : ((removeOne (A + 2 - z) (dedup L)).map (fun x => run A x K)).length =
        (removeOne (A + 2 - z) (dedup L)).length := List.length_map _
    have hsub : ∀ r ∈ dedup ((L.map (fun x => run A x K)).filter (fun r => decide (0 < r))),
        r ∈ (removeOne (A + 2 - z) (dedup L)).map (fun x => run A x K) := by
      intro r hr
      obtain ⟨_, x, hxL, rfl⟩ := hout_mem r hr
      by_cases hxz' : x = A + 2 - z
      · subst x
        refine List.mem_map.mpr ⟨z, ?_, hsame⟩
        exact mem_removeOne_of_ne ((mem_dedup z L).mpr hzL) hzne
      · exact List.mem_map.mpr ⟨x, mem_removeOne_of_ne ((mem_dedup x L).mpr hxL) hxz', rfl⟩
    have hle := nodup_subset_len hout_nd hsub
    omega

/-- Specialization directly to the dyadic fixed cohort `H1Observe.D`:
    if `D N j` contains a mirror pair `{z, 2^(j+1)*N + 2 - z}` (`2*z < 2^(j+1)*N + 2`)
    that breaks by the later observation scale `j' > j`, then `cohortCard (D N j') < cohortCard (D N j)`. -/
theorem dyadic_cohort_drop_of_mirror_break {N j j' z : Nat}
    (hN : 2 ≤ N) (hjj' : j < j') (hz2 : 2 ≤ z)
    (hzlt : 2 * z < 2 ^ (j + 1) * N + 2)
    (hzD : z ∈ D N j) (hmD : 2 ^ (j + 1) * N + 2 - z ∈ D N j)
    (hbreak : ¬ MirrorAt (2 ^ (j + 1) * N) z (2 ^ (j' + 1) * N - 2 ^ (j + 1) * N)) :
    cohortCard (D N j') + 1 ≤ cohortCard (D N j) := by
  let A := 2 ^ (j + 1) * N
  let K := 2 ^ (j' + 1) * N - A
  have hpow_pos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hpow_le : 2 ^ (j + 1) ≤ 2 ^ (j' + 1) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hA2 : 2 ≤ A := by
    dsimp only [A]
    have := Nat.mul_le_mul hpow_pos hN
    omega
  have hAle : A ≤ 2 ^ (j' + 1) * N := by
    dsimp only [A]
    exact Nat.mul_le_mul_right N hpow_le
  have hdrop := cohort_card_drop_of_mirror_break (A := A) (z := z) (K := K) (L := D N j)
    hA2 hz2 hzlt hzD hmD hbreak
  have hsub : ∀ r ∈ dedup (D N j'),
      r ∈ dedup (((D N j).map (fun x => run A x K)).filter (fun r => decide (0 < r))) := by
    intro r hr
    rw [mem_dedup, mem_D] at hr
    rcases hr with ⟨hrpos, y, hy1, hyN, hyr'⟩
    let r0 := run N y (A - N)
    have hAN : N ≤ A := by
      dsimp only [A]
      have := Nat.mul_le_mul_right N hpow_pos
      omega
    have hstep : run N y (2 ^ (j' + 1) * N - N) = run A r0 K := by
      have hsplit : 2 ^ (j' + 1) * N - N = (A - N) + K := by dsimp only [K]; omega
      rw [hsplit, run_add N y (A - N) K, show N + (A - N) = A by omega]
    have hr0_pos : 0 < r0 := by
      apply Nat.pos_of_ne_zero
      intro hz0
      rw [hstep, hz0, run_zero] at hyr'
      omega
    have hr0_mem : r0 ∈ D N j := mem_D.mpr ⟨hr0_pos, y, hy1, hyN, rfl⟩
    rw [mem_dedup, List.mem_filter, List.mem_map, decide_eq_true_eq]
    exact ⟨⟨r0, hr0_mem, by rw [← hstep]; exact hyr'⟩, hrpos⟩
  have hle := nodup_subset_len (dedup_nodup (D N j')) hsub
  unfold cohortCard at hdrop ⊢
  omega

/-! ## Global R5 & Sparse-`K_N` Equivalence Theorems -/

private theorem dies_two_of_prev_unit {M : Nat} (hM4 : 4 ≤ M)
    (hprev : Dies (M - 1) 1) : Dies M 2 := by
  apply dies_of_predecessor (n := M) (u := 1) (by omega)
  · rw [Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
  · exact hprev

private theorem dies_two_of_odd_unit {M : Nat} (hM4 : 4 ≤ M) (hMeven : M % 2 = 0)
    (hOdd : OddUnitsDie) : Dies M 2 :=
  dies_two_of_prev_unit hM4 (hOdd (M - 1) (by omega) (by omega))

private theorem dies_from_mirror_break {n z K : Nat} (hn4 : 4 ≤ n) (hneven : n % 2 = 0)
    (hz2 : 2 ≤ z) (hzn : z ≤ n) (hbreak : ¬ MirrorAt n z K) (hOdd : OddUnitsDie) :
    Dies n z ∧ Dies n (n + 2 - z) := by
  obtain ⟨k, _, _, hcases⟩ := first_mirror_break (by omega) hz2 hzn hbreak
  let M := n + k + 1
  rcases hcases with ⟨hModd, ha1, hb1⟩ | ⟨hMeven, (⟨_, ha0, hb2⟩ | ⟨_, ha2, hb0⟩)⟩
  · obtain ⟨s, hs⟩ := hOdd M (by dsimp only [M]; omega) hModd
    have hdz : Dies n z := ⟨k + 1 + s, by rw [run_add, ha1]; exact hs⟩
    have hdz' : Dies n (n + 2 - z) := ⟨k + 1 + s, by rw [run_add, hb1]; exact hs⟩
    exact ⟨hdz, hdz'⟩
  · obtain ⟨s, hs⟩ := dies_two_of_odd_unit (M := M) (by dsimp only [M]; omega) hMeven hOdd
    exact ⟨⟨k + 1, ha0⟩, ⟨k + 1 + s, by rw [run_add, hb2]; exact hs⟩⟩
  · obtain ⟨s, hs⟩ := dies_two_of_odd_unit (M := M) (by dsimp only [M]; omega) hMeven hOdd
    exact ⟨⟨k + 1 + s, by rw [run_add, ha2]; exact hs⟩, ⟨k + 1, hb0⟩⟩

private theorem even_mod_of_double_mod_even {w n : Nat} (hn : n % 2 = 0) :
    ((2 * w) % n) % 2 = 0 := by
  let q := (2 * w) / n
  have hdiv : n * q + (2 * w) % n = 2 * w := Nat.div_add_mod (2 * w) n
  have hnq : (n * q) % 2 = 0 := by
    have hn2 : n = 2 * (n / 2) := by omega
    rw [hn2, Nat.mul_assoc]
    omega
  omega

/-- **Full R5 Equivalence in `RumorH1`**:
    `AllDie` holds if and only if all odd units `m ≥ 3` terminate (`OddUnitsDie`)
    and arbitrarily late even checkpoints break all eligible even mirror pairs (`EvenCheckpointsBreak`). -/
theorem allDie_iff_r5 :
    AllDie ↔ OddUnitsDie ∧ EvenCheckpointsBreak := by
  constructor
  · intro hAll
    refine ⟨?_, ?_⟩
    · intro m hm3 _
      exact hAll m 1 (by decide) (by omega)
    · intro L
      let n := 2 * (L + 2)
      refine ⟨n, by dsimp only [n]; omega, by dsimp only [n]; omega,
        by dsimp only [n]; omega, ?_⟩
      intro z hz4 hzlt _
      obtain ⟨k, hk0⟩ := hAll n z (by omega) (by omega)
      refine ⟨k, ?_⟩
      intro hm
      unfold MirrorAt at hm
      have hb_le : run n (n + 2 - z) k ≤ n + k := run_le_layer (by omega) k
      omega
  · rintro ⟨hOdd, hEven⟩ t x hx1 hxt
    apply Classical.byContradiction
    intro hnot
    obtain ⟨n, htn, hn4, hneven, hbreak_all⟩ := hEven (t + 4)
    let w := run t x (n - 1 - t)
    generalize hz_def : run t x (n - t) = z
    have hz_step : z = (2 * w) % n := by
      rw [← hz_def]
      dsimp only [w]
      have hsplit : n - t = (n - 1 - t) + 1 := by omega
      rw [hsplit, run, show t + (n - 1 - t) + 1 = n by omega]
    have hz_pos : 1 ≤ z := by
      apply Classical.byContradiction
      intro hnotpos
      have hz0 : z = 0 := by omega
      exact hnot ⟨n - t, by rw [hz_def, hz0]⟩
    have hz_lt : z < n := by
      rw [hz_step]
      exact Nat.mod_lt _ (by omega)
    have hz_even : z % 2 = 0 := by
      rw [hz_step]
      exact even_mod_of_double_mod_even hneven
    have hkill_z : Dies n z → False := by
      rintro ⟨s, hs0⟩
      apply hnot
      refine ⟨(n - t) + s, ?_⟩
      rw [run_add t x (n - t) s, show t + (n - t) = n by omega, hz_def]
      exact hs0
    by_cases hz2 : z = 2
    · rw [hz2] at hkill_z
      exact hkill_z (dies_two_of_odd_unit hn4 hneven hOdd)
    · by_cases hzmid : 2 * z = n + 2
      · have hstep1 : run n z 1 = 1 := by
          change (2 * z) % (n + 1) = 1
          rw [hzmid, show n + 2 = 1 + (n + 1) by omega, add_mod_eq_of_lt (by omega)]
        obtain ⟨s, hs0⟩ := hOdd (n + 1) (by omega) (by omega)
        apply hkill_z
        exact ⟨1 + s, by rw [run_add n z 1 s, hstep1]; exact hs0⟩
      · have hz4 : 4 ≤ z := by omega
        by_cases hz_low : 2 * z < n + 2
        · obtain ⟨K, hK⟩ := hbreak_all z hz4 hz_low hz_even
          exact hkill_z (dies_from_mirror_break hn4 hneven (by omega) (by omega) hK hOdd).1
        · let z' := n + 2 - z
          have hz'4 : 4 ≤ z' := by dsimp only [z']; omega
          have hz'_low : 2 * z' < n + 2 := by dsimp only [z']; omega
          have hz'_even : z' % 2 = 0 := by dsimp only [z']; omega
          obtain ⟨K, hK⟩ := hbreak_all z' hz'4 hz'_low hz'_even
          have hpair := dies_from_mirror_break hn4 hneven (by omega) (by omega) hK hOdd
          rw [show n + 2 - z' = z by dsimp only [z']; omega] at hpair
          exact hkill_z hpair.2

/-- **Sparse-`K_N` Strengthened R5 Equivalence**:
    In conjunction with `OddUnitsDie`, mirror-breaking only needs to hold for the sparse
    observation states `r ∈ K N` (`|K N| = O(N / (log N)^{43/171})`) along any unbounded
    collection `S` of dyadic scales `N`. -/
theorem allDie_iff_sparse_r5 (S : Nat → Prop) (hS : UnboundedDyadic S) :
    AllDie ↔ OddUnitsDie ∧ SparseMirrorBreakOn S := by
  constructor
  · intro hAll
    refine ⟨(allDie_iff_r5.mp hAll).1, ?_⟩
    intro N r _ hN2 _ hK _ _
    rcases hK with ⟨hrpos, y, _, hyN, hyr⟩
    have hrle : r ≤ 2 * N := by
      rw [← hyr]
      have := run_le_layer hyN N
      omega
    obtain ⟨k, hk0⟩ := hAll (2 * N) r hrpos hrle
    refine ⟨k, ?_⟩
    intro hm
    unfold MirrorAt at hm
    have hb_le : run (2 * N) (2 * N + 2 - r) k ≤ 2 * N + k := run_le_layer (by omega) k
    omega
  · rintro ⟨hOdd, hSparse⟩ t x hx1 hxt
    apply Classical.byContradiction
    intro hnot
    obtain ⟨N, hNge, hDia, hSN⟩ := hS (t + 4)
    have hN4 : 4 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    let y := run t x (N - t)
    have hypos : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hy0
      exact hnot ⟨N - t, hy0⟩
    have hyN : y ≤ N := by
      dsimp only [y]
      have := run_le_layer hxt (N - t)
      omega
    generalize hr_def : run N y N = r
    have hrpos : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro hr0
      apply hnot
      refine ⟨(N - t) + N, ?_⟩
      rw [run_add t x (N - t) N, show t + (N - t) = N by omega, hr_def]
      exact hr0
    have hK : K N r := ⟨hrpos, y, hypos, hyN, hr_def⟩
    have hr_step : r = (2 * run N y (N - 1)) % (2 * N) := by
      have hrun : run N y ((N - 1) + 1) = (2 * run N y (N - 1)) % (N + (N - 1) + 1) := rfl
      rw [show (N - 1) + 1 = N by omega, show N + (N - 1) + 1 = 2 * N by omega, hr_def] at hrun
      exact hrun
    have hr_lt : r < 2 * N := by
      rw [hr_step]
      exact Nat.mod_lt _ (by omega)
    have hr_even : r % 2 = 0 := by
      rw [hr_step]
      exact even_mod_of_double_mod_even (by omega)
    have hkill_r : Dies (2 * N) r → False := by
      rintro ⟨s, hs0⟩
      apply hnot
      refine ⟨(N - t) + (N + s), ?_⟩
      rw [run_add t x (N - t) (N + s), show t + (N - t) = N by omega,
        run_add N y N s, show N + N = 2 * N by omega, hr_def]
      exact hs0
    by_cases hr2 : r = 2
    · rw [hr2] at hkill_r
      exact hkill_r (dies_two_of_odd_unit (by omega) (by omega) hOdd)
    · by_cases hrmid : 2 * r = 2 * N + 2
      · have hstep1 : run (2 * N) r 1 = 1 := by
          change (2 * r) % (2 * N + 1) = 1
          rw [hrmid, show 2 * N + 2 = 1 + (2 * N + 1) by omega, add_mod_eq_of_lt (by omega)]
        obtain ⟨s, hs0⟩ := hOdd (2 * N + 1) (by omega) (by omega)
        apply hkill_r
        exact ⟨1 + s, by rw [run_add (2 * N) r 1 s, hstep1]; exact hs0⟩
      · have hr4 : 4 ≤ r := by omega
        obtain ⟨K0, hK0⟩ := hSparse N r hDia hN2 hSN hK hr4 hrmid
        exact hkill_r (dies_from_mirror_break (by omega) (by omega)
          (by omega) (by omega) hK0 hOdd).1

/-- **Five-Class Mod-16 Strengthened Sparse R5 Equivalence**:
    Combining `SparseMirrorBreakOn S` with `unit_layer_mod16` (`{11, 15} mod 16`) and
    `mirror_zero_pred_mod8` (`{5, 7, 13, 15} mod 16`) eliminates `1, 3, 9 mod 16` from `OddUnitsDie`! -/
theorem allDie_iff_sparse_r5_five_mod16 (S : Nat → Prop) (hS : UnboundedDyadic S) :
    AllDie ↔ OddUnitsFiveMod16 ∧ SparseMirrorBreakOn S := by
  constructor
  · intro hAll
    refine ⟨?_, (allDie_iff_sparse_r5 S hS).mp hAll |>.2⟩
    intro m hm15 _
    exact hAll m 1 (by decide) (by omega)
  · rintro ⟨hOdd5, hSparse⟩ t x hx1 hxt
    apply Classical.byContradiction
    intro hnot
    obtain ⟨N, hNge, hDia, hSN⟩ := hS (t + 8)
    have hN8 : 8 ≤ N := by omega
    have hN2 : 2 ≤ N := by omega
    -- Since `N` is dyadic and `8 ≤ N`, `16 ∣ 2 * N`!
    have h2N_mod16 : (2 * N) % 16 = 0 := by
      rcases hDia with ⟨e, he1, rfl⟩
      have he3 : 3 ≤ e := by
        by_cases hlt : e < 3
        · have he12 : e = 1 ∨ e = 2 := by omega
          rcases he12 with rfl | rfl <;> omega
        · omega
      have hdvd : 2 ^ 4 ∣ 2 * 2 ^ e := by
        rw [show 2 * 2 ^ e = 2 ^ (e + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
        exact Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      have h16 : (2 : Nat) ^ 4 = 16 := by decide
      rw [h16] at hq
      omega
    let y := run t x (N - t)
    have hypos : 0 < y := by
      apply Nat.pos_of_ne_zero
      intro hy0
      exact hnot ⟨N - t, hy0⟩
    have hyN : y ≤ N := by
      dsimp only [y]
      have := run_le_layer hxt (N - t)
      omega
    generalize hr_def : run N y N = r
    have hrpos : 0 < r := by
      apply Nat.pos_of_ne_zero
      intro hr0
      apply hnot
      refine ⟨(N - t) + N, ?_⟩
      rw [run_add t x (N - t) N, show t + (N - t) = N by omega, hr_def]
      exact hr0
    have hK : K N r := ⟨hrpos, y, hypos, hyN, hr_def⟩
    have hr_step : r = (2 * run N y (N - 1)) % (2 * N) := by
      have hrun : run N y ((N - 1) + 1) = (2 * run N y (N - 1)) % (N + (N - 1) + 1) := rfl
      rw [show (N - 1) + 1 = N by omega, show N + (N - 1) + 1 = 2 * N by omega, hr_def] at hrun
      exact hrun
    have hr_lt : r < 2 * N := by
      rw [hr_step]
      exact Nat.mod_lt _ (by omega)
    have hr_even : r % 2 = 0 := by
      rw [hr_step]
      exact even_mod_of_double_mod_even (by omega)
    have hkill_r : Dies (2 * N) r → False := by
      rintro ⟨s, hs0⟩
      apply hnot
      refine ⟨(N - t) + (N + s), ?_⟩
      rw [run_add t x (N - t) (N + s), show t + (N - t) = N by omega,
        run_add N y N s, show N + N = 2 * N by omega, hr_def]
      exact hs0
    by_cases hr2 : r = 2
    · -- `2 * N - 1 ≥ 15` and `(2 * N - 1) % 16 = 15`!
      rw [hr2] at hkill_r
      have h15 : (2 * N - 1) % 16 = 15 := by omega
      have hdies_prev : Dies (2 * N - 1) 1 :=
        hOdd5 (2 * N - 1) (by omega) (Or.inr (Or.inr (Or.inr (Or.inr h15))))
      exact hkill_r (dies_two_of_prev_unit (by omega) hdies_prev)
    · -- Note `2 * r = 2 * N + 2` is impossible because `r` is even and `N` is even (`8 ∣ N`)!
      have hrmid : 2 * r ≠ 2 * N + 2 := by omega
      have hr4 : 4 ≤ r := by omega
      obtain ⟨K0, hK0⟩ := hSparse N r hDia hN2 hSN hK hr4 hrmid
      obtain ⟨k, _, _, hcases⟩ :=
        first_mirror_break (n := 2 * N) (z := r) (K := K0) (by omega) (by omega) (by omega) hK0
      let M := 2 * N + k + 1
      rcases hcases with ⟨_, ha1, _⟩ | ⟨_, (⟨_, ha0, _⟩ | ⟨hmz_r, ha2, _⟩)⟩
      · -- Both hit `(M, 1)`, and `r` came from `(N, y)` (`N + (k + 1) ≥ 9 ≥ 4` steps of history!)
        have hhist : run N y (N + (k + 1)) = 1 := by
          rw [run_add N y N (k + 1), hr_def, show N + N = 2 * N by omega]
          exact ha1
        have hm16 := unit_layer_mod16 hyN (by omega : 4 ≤ N + (k + 1)) hhist
        rw [show N + (N + (k + 1)) = M by dsimp only [M]; omega] at hm16
        have hclass5 : M % 16 = 5 ∨ M % 16 = 7 ∨ M % 16 = 11 ∨ M % 16 = 13 ∨ M % 16 = 15 := by
          rcases hm16 with h11 | h15
          · exact Or.inr (Or.inr (Or.inl h11))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h15)))
        obtain ⟨s, hs⟩ := hOdd5 M (by dsimp only [M]; omega) hclass5
        exact hkill_r ⟨k + 1 + s, by rw [run_add, ha1]; exact hs⟩
      · -- `r` itself hit `0` at step `k + 1`!
        exact hkill_r ⟨k + 1, ha0⟩
      · -- `r` hit `2` via `2 * run (2*N) r k = M + 2`, with `N + (k + 1) ≥ 9 ≥ 3` history from `(N, y)`!
        have hhist_mz : 2 * run N y (N + (k + 1) - 1) = N + (N + (k + 1)) + 2 := by
          rw [show N + (k + 1) - 1 = N + k by omega, run_add N y N k, hr_def,
            show N + N = 2 * N by omega,
            show N + (N + (k + 1)) + 2 = (2 * N + k + 1) + 2 by omega]
          exact hmz_r
        have hm8 := mirror_zero_pred_mod8 hyN (by omega : 3 ≤ N + (k + 1)) hhist_mz
        rw [show N + (N + (k + 1)) - 1 = M - 1 by dsimp only [M]; omega] at hm8
        have hclass5 : (M - 1) % 16 = 5 ∨ (M - 1) % 16 = 7 ∨
            (M - 1) % 16 = 11 ∨ (M - 1) % 16 = 13 ∨ (M - 1) % 16 = 15 := by
          omega
        have hdies_prev : Dies (M - 1) 1 :=
          hOdd5 (M - 1) (by dsimp only [M]; omega) hclass5
        obtain ⟨s, hs⟩ := dies_two_of_prev_unit (M := M) (by dsimp only [M]; omega) hdies_prev
        exact hkill_r ⟨k + 1 + s, by rw [run_add, ha2]; exact hs⟩

end RumorH1.MirrorCohort
