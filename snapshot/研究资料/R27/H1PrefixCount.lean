import H1Observe

/-!
# A177356 H1 — Round 27, Module 1: Extensible Prefix Multiplicity & Polynomial Window Criterion

Formalizes Mainline A (§04 and §06):
1. Multiplicity-preserving count `Mh T r h` of extensible binary prefixes `w ∈ {0,1}^h`
   satisfying `0 ≤ 2^h * r - (T * Cw w + Dw w) ≤ T + h + 1`.
2. Equivalence with the product generating-function window sum
   `M_h = ∑_{a=0}^{T+h+1} [X^{2^h r - a}] ∏_{j=1}^h (1 + X^{(T+j) 2^{h-j}})`,
   and the exact discrete row-sum identity over `[0, (T+2) 2^h)` giving `(T+h+2) 2^h`.
3. Outside-window absorption, monotonicity `Mh T r h ≤ Mh T r (h+1) ≤ 2 * Mh T r h`,
   and the exact one-step increment formula `Mh_succ`.
4. Pointwise rigidity (`Mh = 1` before small hits) and the §04 equivalence
   `2 ≤ Mh T r h ↔ ∃ j, 1 ≤ j ∧ j ≤ h ∧ run T r j ≤ 1`, linking directly to `ObsWord` (W).
-/
namespace RumorH1.PrefixCount
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.FirstHit RumorH1.SmallHit RumorH1.Observe

/-- Total subtracted weight `T * C(w) + D(w)` of a formal binary word `w`. -/
def weight (T : Nat) (w : List Nat) : Nat :=
  T * Cw w + Dw w

/-- Extensible prefix condition `0 ≤ 2^h * r - weight T w ≤ T + h + 1` in `Nat`. -/
def validWord (T r : Nat) (w : List Nat) : Bool :=
  decide (weight T w ≤ 2 ^ w.length * r ∧
    2 ^ w.length * r ≤ weight T w + (T + w.length + 1))

/-- Replace each word `w` by its two 1-bit extensions `w ++ [0]` and `w ++ [1]`. -/
def extendWords : List (List Nat) → List (List Nat)
  | [] => []
  | w :: ws => (w ++ [0]) :: (w ++ [1]) :: extendWords ws

/-- Exact enumeration of all `2^h` binary words of length `h`. -/
def words : Nat → List (List Nat)
  | 0 => [[]]
  | h + 1 => extendWords (words h)

/-- Multiplicity-preserving extensible prefix count `M_h(T, r)`. -/
def Mh (T r h : Nat) : Nat :=
  (words h).countP (validWord T r)

/-- Recursive coefficient `[X^m] P_{T,h}(X)` of `∏_{j=1}^h (1 + X^{(T+j) 2^{h-j}})`,
    via `P_{T,h+1}(X) = P_{T,h}(X^2) * (1 + X^{T+h+1})`. -/
def polyCoeff (T : Nat) : Nat → Nat → Nat
  | 0, m => if m = 0 then 1 else 0
  | h + 1, m =>
    (if m % 2 = 0 then polyCoeff T h (m / 2) else 0) +
    (if T + h + 1 ≤ m ∧ (m - (T + h + 1)) % 2 = 0 then
      polyCoeff T h ((m - (T + h + 1)) / 2) else 0)

/-- Sum of `T + h + 2` adjacent coefficients `[X^{target - a}] P_{T,h}(X)` (`target - a < 0` treated as `0`). -/
def polyWindow (T h target : Nat) : Nat :=
  ((List.range (T + h + 2)).map (fun a =>
    if a ≤ target then polyCoeff T h (target - a) else 0)).sum

/-! ## Basic properties of `weight` and `words` -/

theorem weight_append_bit (T : Nat) (w : List Nat) (b : Nat) :
    weight T (w ++ [b]) = 2 * weight T w + b * (T + w.length + 1) := by
  unfold weight
  rw [Cw_append, Dw_append]
  simp only [List.length_singleton, Cw, Dw, List.length_nil, Nat.pow_zero, Nat.pow_one]
  grind

theorem weight_max_bound (T : Nat) : ∀ {w : List Nat}, Binary w →
    weight T w + (T + w.length + 2) ≤ (T + 2) * 2 ^ w.length := by
  intro w hw
  have hcw : Cw w < 2 ^ w.length := Cw_lt_pow w hw
  have hdw : Dw w + w.length + 2 ≤ 2 * 2 ^ w.length := dw_bound hw
  have hmul : T * (Cw w + 1) ≤ T * 2 ^ w.length :=
    Nat.mul_le_mul_left T (by omega)
  unfold weight
  grind

private theorem extendWords_length (ws : List (List Nat)) :
    (extendWords ws).length = 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [extendWords, List.length_cons, ih]
    omega

theorem words_length (h : Nat) : (words h).length = 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [words, extendWords_length, ih, Nat.pow_succ]
    omega

private theorem mem_extendWords {u : List Nat} {ws : List (List Nat)} :
    u ∈ extendWords ws ↔ ∃ w ∈ ws, u = w ++ [0] ∨ u = w ++ [1] := by
  induction ws with
  | nil => simp [extendWords]
  | cons w ws ih =>
    simp only [extendWords, List.mem_cons, ih]
    constructor
    · rintro (rfl | rfl | ⟨v, hv, hvu⟩)
      · exact ⟨w, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨w, Or.inl rfl, Or.inr rfl⟩
      · exact ⟨v, Or.inr hv, hvu⟩
    · rintro ⟨v, (rfl | hv), (rfl | rfl)⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨v, hv, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨v, hv, Or.inr rfl⟩)

private theorem split_last (u : List Nat) (h : 0 < u.length) :
    ∃ w b, u = w ++ [b] := by
  induction u with
  | nil => simp at h
  | cons a u ih =>
    cases u with
    | nil => exact ⟨[], a, rfl⟩
    | cons c cs =>
      obtain ⟨w, b, hwb⟩ := ih (by simp)
      exact ⟨a :: w, b, by simp [hwb]⟩

private theorem append_singleton_inj {w1 w2 : List Nat} {b1 b2 : Nat}
    (h : w1 ++ [b1] = w2 ++ [b2]) : w1 = w2 ∧ b1 = b2 := by
  induction w1 generalizing w2 with
  | nil =>
    cases w2 with
    | nil => simp at h; exact ⟨rfl, h⟩
    | cons a w2 =>
      have hlen := congrArg List.length h
      simp at hlen
  | cons a1 w1 ih =>
    cases w2 with
    | nil =>
      have hlen := congrArg List.length h
      simp at hlen
    | cons a2 w2 =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hw, hb⟩ := ih h.2
      exact ⟨by rw [h.1, hw], hb⟩

theorem mem_words (h : Nat) (u : List Nat) :
    u ∈ words h ↔ Binary u ∧ u.length = h := by
  induction h generalizing u with
  | zero =>
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨by simp [Binary], rfl⟩
    · rintro ⟨_, hl⟩
      exact List.length_eq_zero_iff.mp hl
  | succ h ih =>
    rw [words, mem_extendWords]
    constructor
    · rintro ⟨w, hw, (rfl | rfl)⟩
      · obtain ⟨hbw, hlw⟩ := (ih w).mp hw
        refine ⟨?_, by simp [hlw]⟩
        intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hbw x hx'
        · rw [List.mem_singleton.mp hx']; exact Or.inl rfl
      · obtain ⟨hbw, hlw⟩ := (ih w).mp hw
        refine ⟨?_, by simp [hlw]⟩
        intro x hx
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hbw x hx'
        · rw [List.mem_singleton.mp hx']; exact Or.inr rfl
    · rintro ⟨hbu, hlu⟩
      obtain ⟨w, b, rfl⟩ := split_last u (by omega)
      have hlw : w.length = h := by simpa using hlu
      have hbw : Binary w := fun x hx => hbu x (by simp [hx])
      have hb : b = 0 ∨ b = 1 := hbu b (by simp)
      refine ⟨w, (ih w).mpr ⟨hbw, hlw⟩, ?_⟩
      rcases hb with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl

private theorem extendWords_nodup {ws : List (List Nat)} (hnd : ws.Nodup) :
    (extendWords ws).Nodup := by
  induction ws with
  | nil => simp [extendWords]
  | cons w ws ih =>
    obtain ⟨hnotmem, hnd_tail⟩ := List.nodup_cons.mp hnd
    simp only [extendWords]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, mem_extendWords]
      rintro (heq | ⟨v, hv, (heq | heq)⟩)
      · have := (append_singleton_inj heq).2; omega
      · have := (append_singleton_inj heq).1; subst v; exact hnotmem hv
      · have := (append_singleton_inj heq).2; omega
    · rw [List.nodup_cons]
      refine ⟨?_, ih hnd_tail⟩
      rw [mem_extendWords]
      rintro ⟨v, hv, (heq | heq)⟩
      · have := (append_singleton_inj heq).2; omega
      · have := (append_singleton_inj heq).1; subst v; exact hnotmem hv

theorem words_nodup (h : Nat) : (words h).Nodup := by
  induction h with
  | zero => simp [words]
  | succ h ih =>
    rw [words]
    exact extendWords_nodup ih

/-! ## Outside-window absorption, monotonicity, and exact step increment -/

theorem valid_parent {T r : Nat} {w : List Nat} {b : Nat} (hb : b = 0 ∨ b = 1)
    (hv : validWord T r (w ++ [b]) = true) : validWord T r w = true := by
  unfold validWord at hv ⊢
  simp only [decide_eq_true_eq, List.length_append, List.length_singleton] at hv ⊢
  rw [weight_append_bit, Nat.pow_succ, Nat.mul_right_comm (2 ^ w.length) 2] at hv
  rcases hb with rfl | rfl <;> omega

private theorem child_valid_zero {T r : Nat} {w : List Nat} :
    validWord T r (w ++ [0]) = true ↔
      validWord T r w = true ∧
      2 * (2 ^ w.length * r - weight T w) ≤ T + w.length + 2 := by
  unfold validWord
  simp only [decide_eq_true_eq, List.length_append, List.length_singleton,
    weight_append_bit, Nat.zero_mul, Nat.add_zero]
  rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ w.length) 2]
  omega

private theorem child_valid_one {T r : Nat} {w : List Nat} :
    validWord T r (w ++ [1]) = true ↔
      validWord T r w = true ∧
      T + w.length + 1 ≤ 2 * (2 ^ w.length * r - weight T w) := by
  unfold validWord
  simp only [decide_eq_true_eq, List.length_append, List.length_singleton,
    weight_append_bit, Nat.one_mul]
  rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ w.length) 2]
  omega

/-- Indicator of whether a valid prefix splits into two valid children at step `w.length + 1`. -/
def splitsWord (T r : Nat) (w : List Nat) : Bool :=
  validWord T r w &&
    decide (2 * (2 ^ w.length * r - weight T w) = T + w.length + 1 ∨
            2 * (2 ^ w.length * r - weight T w) = T + w.length + 2)

private theorem countP_extendWords (T r : Nat) (ws : List (List Nat)) :
    (extendWords ws).countP (validWord T r) =
      ws.countP (validWord T r) + ws.countP (splitsWord T r) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [extendWords, List.countP_cons, ih]
    have hz := @child_valid_zero T r w
    have ho := @child_valid_one T r w
    by_cases hvw : validWord T r w = true
    · by_cases hs : splitsWord T r w = true
      · have hs' : 2 * (2 ^ w.length * r - weight T w) = T + w.length + 1 ∨
            2 * (2 ^ w.length * r - weight T w) = T + w.length + 2 := by
          unfold splitsWord at hs
          simpa [hvw, decide_eq_true_eq] using hs
        have h0 : validWord T r (w ++ [0]) = true := hz.mpr ⟨hvw, by omega⟩
        have h1 : validWord T r (w ++ [1]) = true := ho.mpr ⟨hvw, by omega⟩
        simp [hvw, hs, h0, h1]
        omega
      · have hns : ¬ (2 * (2 ^ w.length * r - weight T w) = T + w.length + 1 ∨
            2 * (2 ^ w.length * r - weight T w) = T + w.length + 2) := by
          intro hbad
          apply hs
          unfold splitsWord
          simp [hvw, hbad]
        by_cases hle : 2 * (2 ^ w.length * r - weight T w) ≤ T + w.length + 2
        · have h0 : validWord T r (w ++ [0]) = true := hz.mpr ⟨hvw, hle⟩
          have h1 : validWord T r (w ++ [1]) = false := by
            cases h1b : validWord T r (w ++ [1]) with
            | false => rfl
            | true =>
              have := (ho.mp h1b).2
              omega
          simp [hvw, hs, h0, h1]
          omega
        · have h0 : validWord T r (w ++ [0]) = false := by
            cases h0b : validWord T r (w ++ [0]) with
            | false => rfl
            | true =>
              have := (hz.mp h0b).2
              omega
          have h1 : validWord T r (w ++ [1]) = true := ho.mpr ⟨hvw, by omega⟩
          simp [hvw, hs, h0, h1]
          omega
    · have hvwf : validWord T r w = false := by
        cases hb : validWord T r w with
        | false => rfl
        | true => exact False.elim (hvw hb)
      have hsf : splitsWord T r w = false := by
        unfold splitsWord; simp [hvwf]
      have h0 : validWord T r (w ++ [0]) = false := by
        cases hb : validWord T r (w ++ [0]) with
        | false => rfl
        | true => exact False.elim (hvw ((hz.mp hb).1))
      have h1 : validWord T r (w ++ [1]) = false := by
        cases hb : validWord T r (w ++ [1]) with
        | false => rfl
        | true => exact False.elim (hvw ((ho.mp hb).1))
      simp [hvwf, hsf, h0, h1]

/-- Exact one-step increment law for `M_h(T, r)`. -/
theorem Mh_succ (T r h : Nat) :
    Mh T r (h + 1) = Mh T r h + (words h).countP (splitsWord T r) := by
  unfold Mh
  rw [words]
  exact countP_extendWords T r (words h)

private theorem countP_splits_le (T r : Nat) (ws : List (List Nat)) :
    ws.countP (splitsWord T r) ≤ ws.countP (validWord T r) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.countP_cons]
    by_cases hs : splitsWord T r w = true
    · have hv : validWord T r w = true := by
        unfold splitsWord at hs
        cases hvb : validWord T r w with
        | false => simp [hvb] at hs
        | true => rfl
      simp [hs, hv]
      omega
    · simp [hs]
      cases validWord T r w <;> simp <;> omega

/-- `M_h(T, r)` is monotonically nondecreasing in `h`, and at most doubles per step. -/
theorem Mh_step_bounds (T r h : Nat) :
    Mh T r h ≤ Mh T r (h + 1) ∧ Mh T r (h + 1) ≤ 2 * Mh T r h := by
  rw [Mh_succ]
  have hle : (words h).countP (splitsWord T r) ≤ Mh T r h :=
    countP_splits_le T r (words h)
  omega

theorem Mh_mono (T r : Nat) {h1 h2 : Nat} (hle : h1 ≤ h2) :
    Mh T r h1 ≤ Mh T r h2 := by
  induction h2 with
  | zero =>
    have : h1 = 0 := by omega
    subst h1
    exact Nat.le_refl _
  | succ h2 ih =>
    by_cases heq : h1 = h2 + 1
    · subst h1; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (Mh_step_bounds T r h2).1

theorem Mh_zero {T r : Nat} (hr : r ≤ T + 1) : Mh T r 0 = 1 := by
  unfold Mh words validWord weight
  simp only [Cw, Dw, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.length_nil,
    Nat.pow_zero, Nat.one_mul, List.countP_cons, List.countP_nil]
  have h : decide (0 ≤ r ∧ r ≤ T + 1) = true := decide_eq_true ⟨Nat.zero_le r, hr⟩
  rw [h]
  rfl

theorem Mh_pos {T r : Nat} (hr : r ≤ T) (h : Nat) : 1 ≤ Mh T r h := by
  have h0 : Mh T r 0 = 1 := Mh_zero (by omega)
  have hm := Mh_mono T r (Nat.zero_le h)
  omega

/-! ## Rigidity and the §04 Pointwise Equivalence (`2 ≤ M_h ↔ small hit`) -/

private theorem greedy_valid {T r : Nat} (hr : r ≤ T) (k : Nat) :
    validWord T r (bits T r k) = true ∧
      2 ^ k * r - weight T (bits T r k) = run T r k := by
  have hlen : (bits T r k).length = k := bits_length T r k
  have haff := run_affine T r k hr
  have hle : run T r k ≤ T + k := run_le_layer hr k
  have hw : weight T (bits T r k) + run T r k = 2 ^ k * r := by
    unfold weight
    rw [Nat.mul_comm T (Cw (bits T r k))]
    omega
  refine ⟨?_, by omega⟩
  unfold validWord
  simp only [decide_eq_true_eq, hlen]
  omega

private theorem unique_valid_before_small {T r : Nat} (hr : r ≤ T) :
    ∀ k : Nat, (∀ j, 1 ≤ j → j ≤ k → 2 ≤ run T r j) →
      ∀ w ∈ words k, (validWord T r w = true ↔ w = bits T r k) := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    simp only [words, List.mem_singleton] at hw
    subst w
    simp only [bits, iff_true]
    exact (greedy_valid hr 0).1
  | succ k ih =>
    intro hclear w' hw'
    rw [words, mem_extendWords] at hw'
    obtain ⟨w, hw, hwb⟩ := hw'
    have hih := ih (fun j hj1 hjk => hclear j hj1 (by omega))
    have hlen : w.length = k := ((mem_words k w).mp hw).2
    constructor
    · intro hvw'
      have hb_cases : ∃ b, (b = 0 ∨ b = 1) ∧ w' = w ++ [b] := by
        rcases hwb with rfl | rfl
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨1, Or.inr rfl, rfl⟩
      obtain ⟨b, hb01, rfl⟩ := hb_cases
      have hvw : validWord T r w = true := valid_parent hb01 hvw'
      have hweq : w = bits T r k := (hih w hw).mp hvw
      subst w
      have hrem : 2 ^ (bits T r k).length * r - weight T (bits T r k) = run T r k := by
        rw [bits_length]
        exact (greedy_valid hr k).2
      have hzk_le : run T r k ≤ T + k := run_le_layer hr k
      have hzk1 : 2 ≤ run T r (k + 1) := hclear (k + 1) (by omega) (Nat.le_refl _)
      have hrun_step : run T r (k + 1) = (2 * run T r k) % (T + k + 1) := rfl
      have hbits_step : bits T r (k + 1) =
          bits T r k ++ [bit (T + k) (run T r k)] := by
        simpa [bits] using bits_append T r k 1
      rw [hbits_step]
      by_cases hlt : 2 * run T r k < T + k + 1
      · have hbit0 : bit (T + k) (run T r k) = 0 := by
          unfold bit; simp [hlt]
        rw [hbit0]
        rcases hb01 with rfl | rfl
        · rfl
        · exfalso
          have h1 := (child_valid_one.mp hvw').2
          rw [hrem, bits_length] at h1
          omega
      · have hbit1 : bit (T + k) (run T r k) = 1 := by
          unfold bit; simp [hlt]
        rw [hbit1]
        have hsub : run T r (k + 1) = 2 * run T r k - (T + k + 1) := by
          rw [hrun_step, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rcases hb01 with rfl | rfl
        · exfalso
          have h0 := (child_valid_zero.mp hvw').2
          rw [hrem, bits_length] at h0
          omega
        · rfl
    · rintro rfl
      exact (greedy_valid hr (k + 1)).1

private theorem countP_eq_one_of_unique {α : Type} {xs : List α} {p : α → Bool} {a : α}
    (hnd : xs.Nodup) (hmem : a ∈ xs) (huniq : ∀ x ∈ xs, p x = true ↔ x = a) :
    xs.countP p = 1 := by
  induction xs with
  | nil => simp at hmem
  | cons x xs ih =>
    obtain ⟨hxnot, hnd_tail⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons]
    rcases List.mem_cons.mp hmem with hxa | hmem_tail
    · subst hxa
      have hpx : p a = true := (huniq a (by simp)).mpr rfl
      have hzero : xs.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hpy
        have hyeq : y = a := (huniq y (by simp [hy])).mp hpy
        subst y
        exact hxnot hy
      simp [hpx, hzero]
    · have hpx : p x = false := by
        cases hpb : p x with
        | false => rfl
        | true =>
          have hxeqa : x = a := (huniq x (by simp)).mp hpb
          subst x
          exact False.elim (hxnot hmem_tail)
      have htail := ih hnd_tail hmem_tail (fun y hy => huniq y (by simp [hy]))
      simp [hpx, htail]

/-- Before the first visit to `{0, 1}`, `M_h(T, r) = 1` (even across `z = 2` mirror deaths). -/
theorem Mh_eq_one_of_clear {T r h : Nat} (hr : r ≤ T)
    (hclear : ∀ j, 1 ≤ j → j ≤ h → 2 ≤ run T r j) :
    Mh T r h = 1 := by
  unfold Mh
  have hmem : bits T r h ∈ words h :=
    (mem_words h _).mpr ⟨bits_mem hr h, bits_length T r h⟩
  exact countP_eq_one_of_unique (words_nodup h) hmem (unique_valid_before_small hr h hclear)

/-- Explicit window-gap rigidity: before any visit to `{0, 1}`, every non-greedy binary word
    `w ≠ bits T r h` of length `h` misses `[0, T + h + 1]` completely. -/
theorem non_greedy_misses_window {T r h : Nat} (hr : r ≤ T)
    (hclear : ∀ j, 1 ≤ j → j ≤ h → 2 ≤ run T r j)
    {w : List Nat} (hw : Binary w) (hlen : w.length = h) (hne : w ≠ bits T r h) :
    2 ^ h * r < weight T w ∨ weight T w + (T + h + 2) ≤ 2 ^ h * r := by
  have hmem : w ∈ words h := (mem_words h w).mpr ⟨hw, hlen⟩
  have hnot : validWord T r w ≠ true := by
    intro hv
    exact hne ((unique_valid_before_small hr h hclear w hmem).mp hv)
  unfold validWord at hnot
  simp only [ne_eq, decide_eq_true_eq, hlen] at hnot
  omega

private theorem first_small_from_exists {T r h : Nat}
    (hex : ∃ j, 1 ≤ j ∧ j ≤ h ∧ run T r j ≤ 1) :
    ∃ k, k < h ∧ (∀ i, 1 ≤ i → i ≤ k → 2 ≤ run T r i) ∧ run T r (k + 1) ≤ 1 := by
  obtain ⟨j, hj1, hjh, hjs⟩ := hex
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hprev : ∃ i, 1 ≤ i ∧ i < j ∧ run T r i ≤ 1
    · obtain ⟨i, hi1, hij, his⟩ := hprev
      exact ih i hij hi1 (by omega) his
    · refine ⟨j - 1, by omega, ?_, ?_⟩
      · intro i hi1 hik
        apply Classical.byContradiction
        intro hnot
        exact hprev ⟨i, hi1, by omega, by omega⟩
      · rwa [show j - 1 + 1 = j by omega]

/-- **Mainline A / §04 Equivalence Theorem**:
    For `1 ≤ r ≤ T` and `1 ≤ h`, `2 ≤ M_h(T, r)` holds if and only if the greedy orbit
    visits `{0, 1}` at some positive step `1 ≤ j ≤ h`. -/
theorem two_le_Mh_iff_small {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T) :
    2 ≤ Mh T r h ↔ ∃ j, 1 ≤ j ∧ j ≤ h ∧ run T r j ≤ 1 := by
  constructor
  · intro hM
    by_cases hh0 : h = 0
    · subst h
      rw [Mh_zero (by omega)] at hM
      omega
    · apply Classical.byContradiction
      intro hnone
      have hclear : ∀ j, 1 ≤ j → j ≤ h → 2 ≤ run T r j := by
        intro j hj1 hjh
        apply Classical.byContradiction
        intro hlt2
        exact hnone ⟨j, hj1, hjh, by omega⟩
      have hone := Mh_eq_one_of_clear hrT hclear
      omega
  · intro hex
    obtain ⟨k, hkh, hclear, hk1⟩ := first_small_from_exists hex
    have hzk_pos : 1 ≤ run T r k := by
      cases k with
      | zero => simpa [run] using hr1
      | succ k' =>
        have := hclear (k' + 1) (by omega) (Nat.le_refl _)
        omega
    have hzk_le : run T r k ≤ T + k := run_le_layer hrT k
    have hdouble : 2 * run T r k = T + k + 1 ∨ 2 * run T r k = T + k + 2 := by
      have hstep : (2 * run T r k) % (T + k + 1) ≤ 1 := hk1
      by_cases hlt : 2 * run T r k < T + k + 1
      · rw [Nat.mod_eq_of_lt hlt] at hstep
        omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hstep
        omega
    have hg := greedy_valid hrT k
    have hsplit : splitsWord T r (bits T r k) = true := by
      unfold splitsWord
      rw [hg.1, Bool.true_and, decide_eq_true_eq, bits_length, hg.2]
      exact hdouble
    have hmem : bits T r k ∈ words k :=
      (mem_words k _).mpr ⟨bits_mem hrT k, bits_length T r k⟩
    have hcnt_pos : 1 ≤ (words k).countP (splitsWord T r) := by
      have hne0 : (words k).countP (splitsWord T r) ≠ 0 := by
        rw [Ne, List.countP_eq_zero]
        intro hall
        exact hall _ hmem hsplit
      omega
    have hMk : Mh T r k = 1 := Mh_eq_one_of_clear hrT hclear
    have hMk1 : 2 ≤ Mh T r (k + 1) := by
      rw [Mh_succ, hMk]
      omega
    exact Nat.le_trans hMk1 (Mh_mono T r (by omega))

/-- **Equivalence with Condition W (`ObsWord`)**:
    Condition W holds if and only if every `r ∈ K_N` at every dyadic scale `N ≥ 2`
    eventually develops at least two extensible prefixes (`2 ≤ Mh (2*N) r h`). -/
theorem obsWord_iff_Mh :
    ObsWord ↔ ∀ N r, Dyadic N → 2 ≤ N → K N r → ∃ h, 1 ≤ h ∧ 2 ≤ Mh (2 * N) r h := by
  constructor
  · intro hObs N r hDia hN2 hK
    rcases hK with ⟨hrpos, y, hy1, hyN, hyr⟩
    have hrle : r ≤ 2 * N := by
      rw [← hyr]
      have := run_le_layer hyN N
      omega
    obtain ⟨d, r', hRaw⟩ := hObs N r hDia hN2 trivial ⟨hrpos, y, hy1, hyN, hyr⟩
    obtain ⟨i, hi1, _, his⟩ := raw_forces_small (by omega) hrle hRaw
    exact ⟨i, hi1, (two_le_Mh_iff_small hrpos hrle).mpr ⟨i, hi1, Nat.le_refl i, his⟩⟩
  · intro hMh N r hDia hN2 _ hK
    rcases hK with ⟨hrpos, y, hy1, hyN, hyr⟩
    have hrle : r ≤ 2 * N := by
      rw [← hyr]
      have := run_le_layer hyN N
      omega
    obtain ⟨h, hh1, hM2⟩ := hMh N r hDia hN2 ⟨hrpos, y, hy1, hyN, hyr⟩
    obtain ⟨j, hj1, _, hjs⟩ := (two_le_Mh_iff_small hrpos hrle).mp hM2
    have haff := run_affine (2 * N) r j hrle
    refine ⟨j, run (2 * N) r j, hj1, hjs, bits (2 * N) r j,
      bits_mem hrle j, bits_length (2 * N) r j, ?_⟩
    rw [Nat.mul_comm (2 * N)]
    omega

/-! ## Polynomial Generating-Function Equivalence & Total Row-Mass Identity -/

private theorem countP_extend_weight (T h m : Nat) (ws : List (List Nat))
    (hlen : ∀ w ∈ ws, w.length = h) :
    (extendWords ws).countP (fun w => decide (weight T w = m)) =
      (if m % 2 = 0 then ws.countP (fun w => decide (weight T w = m / 2)) else 0) +
      (if T + h + 1 ≤ m ∧ (m - (T + h + 1)) % 2 = 0 then
        ws.countP (fun w => decide (weight T w = (m - (T + h + 1)) / 2)) else 0) := by
  induction ws with
  | nil =>
    simp only [extendWords, List.countP_nil]
    split <;> split <;> rfl
  | cons w ws ih =>
    have hlw : w.length = h := hlen w (by simp)
    have htail := ih (fun u hu => hlen u (by simp [hu]))
    simp only [extendWords, List.countP_cons, htail,
      weight_append_bit, hlw, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
    by_cases hm2 : m % 2 = 0
    · by_cases hm1 : T + h + 1 ≤ m ∧ (m - (T + h + 1)) % 2 = 0
      · simp only [hm2, hm1, ↓reduceIte, and_self]
        have h0eq : decide (2 * weight T w = m) = decide (weight T w = m / 2) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        have h1eq : decide (2 * weight T w + (T + h + 1) = m) =
            decide (weight T w = (m - (T + h + 1)) / 2) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        rw [h0eq, h1eq]
        omega
      · simp only [hm2, hm1, ↓reduceIte]
        have h0eq : decide (2 * weight T w = m) = decide (weight T w = m / 2) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        have h1f : decide (2 * weight T w + (T + h + 1) = m) = false := by
          cases hb : decide (2 * weight T w + (T + h + 1) = m) with
          | false => rfl
          | true =>
            simp only [decide_eq_true_eq] at hb
            exact False.elim (hm1 ⟨by omega, by omega⟩)
        rw [h0eq, h1f]
        simp
    · by_cases hm1 : T + h + 1 ≤ m ∧ (m - (T + h + 1)) % 2 = 0
      · simp only [hm2, hm1, ↓reduceIte, and_self]
        have h0f : decide (2 * weight T w = m) = false := by
          cases hb : decide (2 * weight T w = m) with
          | false => rfl
          | true =>
            simp only [decide_eq_true_eq] at hb
            omega
        have h1eq : decide (2 * weight T w + (T + h + 1) = m) =
            decide (weight T w = (m - (T + h + 1)) / 2) := by
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          omega
        rw [h0f, h1eq]
        simp
      · simp only [hm2, hm1, ↓reduceIte]
        have h0f : decide (2 * weight T w = m) = false := by
          cases hb : decide (2 * weight T w = m) with
          | false => rfl
          | true =>
            simp only [decide_eq_true_eq] at hb
            omega
        have h1f : decide (2 * weight T w + (T + h + 1) = m) = false := by
          cases hb : decide (2 * weight T w + (T + h + 1) = m) with
          | false => rfl
          | true =>
            simp only [decide_eq_true_eq] at hb
            exact False.elim (hm1 ⟨by omega, by omega⟩)
        rw [h0f, h1f]
        simp

/-- `[X^m] P_{T,h}(X)` equals the exact multiplicity of weight `m` in `{0,1}^h`. -/
theorem polyCoeff_eq_countP (T h m : Nat) :
    polyCoeff T h m = (words h).countP (fun w => decide (weight T w = m)) := by
  induction h generalizing m with
  | zero =>
    unfold polyCoeff words weight
    simp only [Cw, Dw, Nat.mul_zero, Nat.add_zero, List.countP_cons, List.countP_nil]
    by_cases hm : m = 0
    · subst hm; rfl
    · have h0m : ¬ (0 = m) := fun h => hm h.symm
      simp [hm, h0m]
  | succ h ih =>
    rw [polyCoeff, ih (m / 2), ih ((m - (T + h + 1)) / 2), words]
    symm
    exact countP_extend_weight T h m (words h) (fun w hw => ((mem_words h w).mp hw).2)

private theorem range_indicator_sum (W S target : Nat) :
    ((List.range W).map (fun a =>
      if a ≤ target then (if S = target - a then 1 else 0) else 0)).sum =
    if S ≤ target ∧ target < S + W then 1 else 0 := by
  induction W with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
    split
    · rename_i h; omega
    · rfl
  | succ W ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases h1 : S ≤ target ∧ target < S + W
    · have h2 : S ≤ target ∧ target < S + (W + 1) := by omega
      have h3 : ¬ (W ≤ target ∧ S = target - W) := by omega
      simp only [h1, h2, ↓reduceIte, and_self]
      split
      · rename_i hw
        split
        · rename_i hs; exact False.elim (h3 ⟨hw, hs⟩)
        · omega
      · omega
    · by_cases h2 : S ≤ target ∧ target < S + (W + 1)
      · have hw : W ≤ target := by omega
        have hs : S = target - W := by omega
        rw [if_neg h1, if_pos h2, if_pos hw, if_pos hs]
      · simp only [h1, h2, ↓reduceIte]
        split
        · rename_i hw
          split
          · rename_i hs; omega
          · rfl
        · rfl

private theorem sum_zero_map (L : List Nat) (f : Nat → Nat) (hf : ∀ x ∈ L, f x = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, hf a (by simp),
      ih (fun x hx => hf x (by simp [hx]))]

private theorem countP_window_list (T h target : Nat) (ws : List (List Nat))
    (hlen : ∀ w ∈ ws, w.length = h) :
    ws.countP (fun w => decide (weight T w ≤ target ∧ target ≤ weight T w + (T + h + 1))) =
      ((List.range (T + h + 2)).map (fun a =>
        if a ≤ target then ws.countP (fun w => decide (weight T w = target - a)) else 0)).sum := by
  induction ws with
  | nil =>
    simp only [List.countP_nil]
    symm
    exact sum_zero_map _ _ (fun a _ => by split <;> rfl)
  | cons w ws ih =>
    have htail := ih (fun u hu => hlen u (by simp [hu]))
    have hsum_add : ∀ (L : List Nat) (f g : Nat → Nat),
        (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
      intro L f g
      induction L with
      | nil => rfl
      | cons x L ihL =>
        simp only [List.map_cons, List.sum_cons, ihL]
        omega
    have hsplit_map :
        ((List.range (T + h + 2)).map (fun a =>
          if a ≤ target then (w :: ws).countP (fun u => decide (weight T u = target - a)) else 0)).sum =
        ((List.range (T + h + 2)).map (fun a =>
          if a ≤ target then (if weight T w = target - a then 1 else 0) else 0)).sum +
        ((List.range (T + h + 2)).map (fun a =>
          if a ≤ target then ws.countP (fun u => decide (weight T u = target - a)) else 0)).sum := by
      rw [← hsum_add]
      apply congrArg List.sum
      apply List.map_congr_left
      intro a _
      by_cases ha : a ≤ target
      · simp only [ha, ↓reduceIte, List.countP_cons]
        by_cases heq : weight T w = target - a <;> simp [heq] <;> omega
      · simp [ha]
    rw [hsplit_map, ← htail, range_indicator_sum, List.countP_cons]
    by_cases hcond : weight T w ≤ target ∧ target ≤ weight T w + (T + h + 1)
    · have hcond' : weight T w ≤ target ∧ target < weight T w + (T + h + 2) := by omega
      simp [hcond, hcond']
      omega
    · have hcond' : ¬ (weight T w ≤ target ∧ target < weight T w + (T + h + 2)) := by omega
      simp [hcond, hcond']

/-- **Polynomial Window Theorem (§06 Mainline A)**:
    `Mh T r h` equals the sum of `T + h + 2` consecutive coefficients of `P_{T,h}(X)`
    ending at degree `2^h * r`. -/
theorem Mh_eq_polyWindow (T r h : Nat) :
    Mh T r h = polyWindow T h (2 ^ h * r) := by
  unfold Mh polyWindow
  have heq_cnt :
      (words h).countP (validWord T r) =
      (words h).countP (fun w =>
        decide (weight T w ≤ 2 ^ h * r ∧ 2 ^ h * r ≤ weight T w + (T + h + 1))) := by
    have hcongr : ∀ ws : List (List Nat), (∀ w ∈ ws, w.length = h) →
        ws.countP (validWord T r) =
        ws.countP (fun w =>
          decide (weight T w ≤ 2 ^ h * r ∧ 2 ^ h * r ≤ weight T w + (T + h + 1))) := by
      intro ws hws
      induction ws with
      | nil => rfl
      | cons w ws ih =>
        have hlw : w.length = h := hws w (by simp)
        simp only [List.countP_cons, validWord, hlw]
        rw [ih (fun u hu => hws u (by simp [hu]))]
    exact hcongr (words h) (fun w hw => ((mem_words h w).mp hw).2)
  rw [heq_cnt, countP_window_list T h (2 ^ h * r) (words h)
    (fun w hw => ((mem_words h w).mp hw).2)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases ha : a ≤ 2 ^ h * r
  · simp [ha, polyCoeff_eq_countP]
  · simp [ha]

private theorem sum_interval_hits (S W M : Nat) (hfit : S + W ≤ M) :
    ((List.range M).map (fun t => if S ≤ t ∧ t < S + W then 1 else 0)).sum = W := by
  induction M generalizing W with
  | zero =>
    have : W = 0 := by omega
    subst W; rfl
  | succ M ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    by_cases hfit' : S + W ≤ M
    · rw [ih W hfit']
      have hnot : ¬ (S ≤ M ∧ M < S + W) := by omega
      simp [hnot]
    · have heq : S + W = M + 1 := by omega
      cases W with
      | zero =>
        have hlast0 : (if S ≤ M ∧ M < S + 0 then 1 else 0) = 0 := by
          split
          · rename_i hc; omega
          · rfl
        rw [hlast0, Nat.add_zero]
        exact sum_zero_map _ _ (fun t _ => by
          split
          · rename_i hc; omega
          · rfl)
      | succ W' =>
        have hfitW : S + W' ≤ M := by omega
        have hcongr :
            ((List.range M).map (fun t => if S ≤ t ∧ t < S + (W' + 1) then 1 else 0)).sum =
            ((List.range M).map (fun t => if S ≤ t ∧ t < S + W' then 1 else 0)).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro t ht
          have htm : t < M := List.mem_range.mp ht
          have hiff : (S ≤ t ∧ t < S + (W' + 1)) ↔ (S ≤ t ∧ t < S + W') := by omega
          by_cases hc : S ≤ t ∧ t < S + W'
          · simp [hc, hiff.mpr hc]
          · have hnc : ¬ (S ≤ t ∧ t < S + (W' + 1)) := fun h => hc (hiff.mp h)
            simp [hc, hnc]
        rw [hcongr, ih W' hfitW]
        have hlast : S ≤ M ∧ M < S + (W' + 1) := by omega
        simp [hlast]

/-- **Exact Total Window-Mass Identity**:
    Summing the window count `polyWindow T h m` across all integer targets `0 ≤ m < (T+2)*2^h`
    equals `(T + h + 2) * 2^h`, so the discrete row average is identically `1 + h/(T+2)`. -/
theorem total_window_mass (T h : Nat) :
    ((List.range ((T + 2) * 2 ^ h)).map (fun m => polyWindow T h m)).sum =
      (T + h + 2) * 2 ^ h := by
  have hword_mass : ∀ ws : List (List Nat),
      (∀ w ∈ ws, Binary w ∧ w.length = h) →
      ((List.range ((T + 2) * 2 ^ h)).map (fun m =>
        ws.countP (fun w =>
          decide (weight T w ≤ m ∧ m ≤ weight T w + (T + h + 1))))).sum =
      (T + h + 2) * ws.length := by
    intro ws hws
    induction ws with
    | nil =>
      simp only [List.countP_nil, List.length_nil, Nat.mul_zero]
      exact sum_zero_map _ _ (fun _ _ => rfl)
    | cons w ws ih =>
      obtain ⟨hbw, hlw⟩ := hws w (by simp)
      have htail := ih (fun u hu => hws u (by simp [hu]))
      have hfit : weight T w + (T + h + 2) ≤ (T + 2) * 2 ^ h := by
        have hb := weight_max_bound T hbw
        rwa [hlw] at hb
      have hsum_add : ∀ (L : List Nat) (f g : Nat → Nat),
          (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
        intro L f g
        induction L with
        | nil => rfl
        | cons x L ihL => simp only [List.map_cons, List.sum_cons, ihL]; omega
      have hsplit :
          ((List.range ((T + 2) * 2 ^ h)).map (fun m =>
            (w :: ws).countP (fun u =>
              decide (weight T u ≤ m ∧ m ≤ weight T u + (T + h + 1))))).sum =
          ((List.range ((T + 2) * 2 ^ h)).map (fun m =>
            if weight T w ≤ m ∧ m < weight T w + (T + h + 2) then 1 else 0)).sum +
          ((List.range ((T + 2) * 2 ^ h)).map (fun m =>
            ws.countP (fun u =>
              decide (weight T u ≤ m ∧ m ≤ weight T u + (T + h + 1))))).sum := by
        rw [← hsum_add]
        apply congrArg List.sum
        apply List.map_congr_left
        intro m _
        simp only [List.countP_cons]
        by_cases hc : weight T w ≤ m ∧ m ≤ weight T w + (T + h + 1)
        · have hc' : weight T w ≤ m ∧ m < weight T w + (T + h + 2) := by omega
          simp [hc, hc']
          omega
        · have hc' : ¬ (weight T w ≤ m ∧ m < weight T w + (T + h + 2)) := by omega
          simp [hc, hc']
      rw [hsplit, sum_interval_hits _ _ _ hfit, htail, List.length_cons, Nat.mul_succ]
      omega
  have hcongr :
      ((List.range ((T + 2) * 2 ^ h)).map (fun m => polyWindow T h m)).sum =
      ((List.range ((T + 2) * 2 ^ h)).map (fun m =>
        (words h).countP (fun w =>
          decide (weight T w ≤ m ∧ m ≤ weight T w + (T + h + 1))))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro m _
    unfold polyWindow
    rw [countP_window_list T h m (words h) (fun w hw => ((mem_words h w).mp hw).2)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a _
    by_cases ha : a ≤ m
    · simp [ha, polyCoeff_eq_countP]
    · simp [ha]
  rw [hcongr, hword_mass (words h) (fun w hw => (mem_words h w).mp hw), words_length]

end RumorH1.PrefixCount
