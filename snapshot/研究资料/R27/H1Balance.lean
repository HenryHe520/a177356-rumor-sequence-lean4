import H1PrefixCount

/-!
# A177356 H1 — Round 27, Module 2: Centered Signed Balance & Exact Prefix Doubling

Formalizes Mainline B (§05 and §06) and unifies it with Mainline A's prefix count `Mh`:
1. Exact decomposition `Mh T r h = 2 ^ (topUnits T r h) + polyCoeff T h (2^h * r)`
   valid for all `1 ≤ r ≤ T` and all `h ≥ 0` (even across `z = 2` mirror seams and after death),
   proving the exact `2^q` positive-prefix doubling law across unit visits.
2. Centered signed balance coordinate `bal T r k = (T + k + 2) - 2 * run T r k ∈ Int`:
   - Parity lock `bal ≡ layer (mod 2)` and center trichotomy at `{-1, 0, +1}`;
   - Modulo-free `±1` greedy balancing recurrence `bal(k+1) = 2*bal(k) + sgnBit*(T+k+1)`;
   - Folded tent law `|bal(k+1)| = |2*|bal(k)| - (T+k+1)|` prior to termination `bal = +1`;
   - Universal `±1` exponential sum identity `bal T r h = 2^h * bal T r 0 + signedSum T (bits T r h)`,
     yielding §06 Mainline B's unit-return balance condition `∑_{j=s}^{t-1} (2 b_j - 1) j 2^{t-1-j} = 0`
     and unit-termination condition `∑_{j=s}^{t-1} (2 b_j - 1) j 2^{t-1-j} = +1` as exact equivalences.
-/
namespace RumorH1.Balance
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic
  RumorH1.FirstHit RumorH1.SmallHit RumorH1.Fold RumorH1.PrefixCount

/-! ## Part 1: Exact `2^q + [X^{2^h r}] P_{T,h}` Closed Form for `M_h(T, r)` -/

/-- Extensible prefix with strictly positive remainder `1 ≤ 2^h * r - weight T w ≤ T + h + 1`. -/
def posValidWord (T r : Nat) (w : List Nat) : Bool :=
  decide (weight T w + 1 ≤ 2 ^ w.length * r ∧
    2 ^ w.length * r ≤ weight T w + (T + w.length + 1))

/-- Count of strictly positive extensible prefixes of length `h`. -/
def posMh (T r h : Nat) : Nat :=
  (words h).countP (posValidWord T r)

/-- Number of positive-time unit visits `top T r j = 1` for `1 ≤ j ≤ h`. -/
def topUnits (T r : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => topUnits T r h + (if top T r (h + 1) = 1 then 1 else 0)

/-- Number of positive-time unit visits `run T r j = 1` for `1 ≤ j ≤ h`. -/
def runUnits (T r : Nat) : Nat → Nat
  | 0 => 0
  | h + 1 => runUnits T r h + (if run T r (h + 1) = 1 then 1 else 0)

private theorem Mh_split_pos_zero_list (T r h : Nat) (ws : List (List Nat))
    (hlen : ∀ w ∈ ws, w.length = h) :
    ws.countP (validWord T r) =
      ws.countP (posValidWord T r) +
      ws.countP (fun w => decide (weight T w = 2 ^ h * r)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hlw : w.length = h := hlen w (by simp)
    have htail := ih (fun u hu => hlen u (by simp [hu]))
    simp only [List.countP_cons, htail, validWord, posValidWord, hlw]
    by_cases heq : weight T w = 2 ^ h * r
    · have hv : decide (weight T w ≤ 2 ^ h * r ∧
          2 ^ h * r ≤ weight T w + (T + h + 1)) = true :=
        decide_eq_true (by omega)
      have hp : decide (weight T w + 1 ≤ 2 ^ h * r ∧
          2 ^ h * r ≤ weight T w + (T + h + 1)) = false :=
        decide_eq_false (by omega)
      have hz : decide (weight T w = 2 ^ h * r) = true :=
        decide_eq_true heq
      rw [hv, hp, hz]
      simp only [↓reduceIte, Bool.false_eq_true]
      omega
    · have hz : decide (weight T w = 2 ^ h * r) = false :=
        decide_eq_false heq
      have hiff : decide (weight T w ≤ 2 ^ h * r ∧
          2 ^ h * r ≤ weight T w + (T + h + 1)) =
          decide (weight T w + 1 ≤ 2 ^ h * r ∧
          2 ^ h * r ≤ weight T w + (T + h + 1)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        omega
      rw [hz, hiff]
      cases decide (weight T w + 1 ≤ 2 ^ h * r ∧
          2 ^ h * r ≤ weight T w + (T + h + 1)) with
      | false =>
        simp only [↓reduceIte, Bool.false_eq_true]
        omega
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true]
        omega

theorem Mh_eq_posMh_add_polyCoeff (T r h : Nat) :
    Mh T r h = posMh T r h + polyCoeff T h (2 ^ h * r) := by
  unfold Mh posMh
  rw [polyCoeff_eq_countP]
  exact Mh_split_pos_zero_list T r h (words h) (fun w hw => ((mem_words h w).mp hw).2)

private theorem pos_child_zero {T r : Nat} {w : List Nat} :
    posValidWord T r (w ++ [0]) = true ↔
      posValidWord T r w = true ∧
      2 * (2 ^ w.length * r - weight T w) ≤ T + w.length + 2 := by
  unfold posValidWord
  simp only [decide_eq_true_eq, List.length_append, List.length_singleton,
    weight_append_bit, Nat.zero_mul, Nat.add_zero]
  rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ w.length) 2]
  omega

private theorem pos_child_one {T r : Nat} {w : List Nat} :
    posValidWord T r (w ++ [1]) = true ↔
      posValidWord T r w = true ∧
      T + w.length + 2 ≤ 2 * (2 ^ w.length * r - weight T w) := by
  unfold posValidWord
  simp only [decide_eq_true_eq, List.length_append, List.length_singleton,
    weight_append_bit, Nat.one_mul]
  rw [Nat.pow_succ, Nat.mul_right_comm (2 ^ w.length) 2]
  omega

private theorem posValid_forces_midpoint_iff_top_one {T r h : Nat}
    (hr1 : 1 ≤ r) (hrT : r ≤ T) {w : List Nat}
    (hbw : Binary w) (hlw : w.length = h) (hpv : posValidWord T r w = true) :
    2 * (2 ^ w.length * r - weight T w) = T + w.length + 2 ↔
      top T r (h + 1) = 1 := by
  unfold posValidWord at hpv
  simp only [decide_eq_true_eq] at hpv
  let R := 2 ^ h * r - weight T w
  have hR1 : 1 ≤ R := by dsimp only [R]; rw [hlw] at hpv; omega
  have hRle : R ≤ T + h + 1 := by dsimp only [R]; rw [hlw] at hpv; omega
  have hrep : Rep T r h R := by
    refine ⟨w, hbw, hlw, ?_⟩
    dsimp only [R]
    unfold weight at hpv ⊢
    rw [hlw] at hpv
    omega
  have hclass := (positive_iff hr1 hrT hR1 hRle).mp hrep
  have htb := top_bounds hr1 hrT h
  have htop_succ : top T r (h + 1) = topStep (T + h + 1) (top T r h) := rfl
  rw [hlw]
  change 2 * R = T + h + 2 ↔ top T r (h + 1) = 1
  rw [htop_succ]
  unfold topStep
  rcases hclass with hEq | ⟨_, hSum⟩
  · split <;> omega
  · split <;> omega

private theorem countP_extend_posValid {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T)
    (ws : List (List Nat)) (hws : ∀ w ∈ ws, Binary w ∧ w.length = h) :
    (extendWords ws).countP (posValidWord T r) =
      (if top T r (h + 1) = 1 then 2 else 1) * ws.countP (posValidWord T r) := by
  induction ws with
  | nil => simp [extendWords]
  | cons w ws ih =>
    obtain ⟨hbw, hlw⟩ := hws w (by simp)
    have htail := ih (fun u hu => hws u (by simp [hu]))
    simp only [extendWords, List.countP_cons, htail]
    have hz := @pos_child_zero T r w
    have ho := @pos_child_one T r w
    by_cases hpv : posValidWord T r w = true
    · have hmid := posValid_forces_midpoint_iff_top_one hr1 hrT hbw hlw hpv
      by_cases htop1 : top T r (h + 1) = 1
      · have h2R : 2 * (2 ^ w.length * r - weight T w) = T + w.length + 2 :=
          hmid.mpr htop1
        have h0 : posValidWord T r (w ++ [0]) = true := hz.mpr ⟨hpv, by omega⟩
        have h1 : posValidWord T r (w ++ [1]) = true := ho.mpr ⟨hpv, by omega⟩
        simp [hpv, htop1, h0, h1]
        omega
      · have hne : 2 * (2 ^ w.length * r - weight T w) ≠ T + w.length + 2 :=
          fun he => htop1 (hmid.mp he)
        by_cases hle : 2 * (2 ^ w.length * r - weight T w) ≤ T + w.length + 2
        · have h0 : posValidWord T r (w ++ [0]) = true := hz.mpr ⟨hpv, hle⟩
          have h1 : posValidWord T r (w ++ [1]) = false := by
            cases hb : posValidWord T r (w ++ [1]) with
            | false => rfl
            | true => have := (ho.mp hb).2; omega
          simp [hpv, htop1, h0, h1]
        · have h0 : posValidWord T r (w ++ [0]) = false := by
            cases hb : posValidWord T r (w ++ [0]) with
            | false => rfl
            | true => have := (hz.mp hb).2; omega
          have h1 : posValidWord T r (w ++ [1]) = true := ho.mpr ⟨hpv, by omega⟩
          simp [hpv, htop1, h0, h1]
    · have hpvf : posValidWord T r w = false := by
        cases hb : posValidWord T r w with
        | false => rfl
        | true => exact False.elim (hpv hb)
      have h0 : posValidWord T r (w ++ [0]) = false := by
        cases hb : posValidWord T r (w ++ [0]) with
        | false => rfl
        | true => exact False.elim (hpv (hz.mp hb).1)
      have h1 : posValidWord T r (w ++ [1]) = false := by
        cases hb : posValidWord T r (w ++ [1]) with
        | false => rfl
        | true => exact False.elim (hpv (ho.mp hb).1)
      simp [hpvf, h0, h1]

/-- Exact closed form for positive extensible prefixes: `posMh T r h = 2 ^ (topUnits T r h)`. -/
theorem posMh_eq_two_pow {T r : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T) (h : Nat) :
    posMh T r h = 2 ^ topUnits T r h := by
  induction h with
  | zero =>
    unfold posMh words posValidWord weight topUnits
    simp only [Cw, Dw, Nat.mul_zero, Nat.add_zero, Nat.zero_add, List.length_nil,
      Nat.pow_zero, Nat.one_mul, List.countP_cons, List.countP_nil]
    have ht : decide (1 ≤ r ∧ r ≤ T + 1) = true := decide_eq_true ⟨hr1, by omega⟩
    rw [ht]
    rfl
  | succ h ih =>
    unfold posMh
    rw [words, countP_extend_posValid hr1 hrT (words h)
      (fun w hw => (mem_words h w).mp hw)]
    change (if top T r (h + 1) = 1 then 2 else 1) * posMh T r h =
      2 ^ topUnits T r (h + 1)
    rw [ih, topUnits]
    by_cases h1 : top T r (h + 1) = 1
    · simp [h1, Nat.pow_succ, Nat.mul_comm]
    · simp [h1]

/-- **Unified Prefix Multiplicity Formula (§04–§05)**:
    For every `1 ≤ r ≤ T` and `h ≥ 0`, `M_h(T, r)` equals `2^(unit visits of top)`
    plus the exact number `[X^{2^h r}] P_{T,h}(X)` of finite representations of length `≤ h`. -/
theorem Mh_closed_form {T r : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T) (h : Nat) :
    Mh T r h = 2 ^ topUnits T r h + polyCoeff T h (2 ^ h * r) := by
  rw [Mh_eq_posMh_add_polyCoeff, posMh_eq_two_pow hr1 hrT h]

theorem topUnits_eq_runUnits_of_alive {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T)
    (halive : 1 ≤ run T r h) : topUnits T r h = runUnits T r h := by
  have hpos_all : ∀ j, j ≤ h → run T r j = top T r j := by
    intro j hj
    rcases top_or_zero hr1 hrT j with heq | hz
    · exact heq
    · exfalso
      have hz_h := zero_at_of_dies_of_le hz hj
      omega
  have haux : ∀ k, k ≤ h → topUnits T r k = runUnits T r k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [topUnits, runUnits, ih (by omega), hpos_all (k + 1) hk]
  exact haux h (Nat.le_refl h)

/-- Before death (`1 ≤ run T r h`), `q` unit visits force `2^q = posMh T r h ≤ Mh T r h`. -/
theorem two_pow_runUnits_le_Mh {T r h : Nat} (hr1 : 1 ≤ r) (hrT : r ≤ T)
    (halive : 1 ≤ run T r h) :
    2 ^ runUnits T r h ≤ Mh T r h := by
  rw [Mh_closed_form hr1 hrT h, ← topUnits_eq_runUnits_of_alive hr1 hrT halive]
  omega

/-! ## Part 2: Centered Signed Balance Dynamical System & §06 Mainline B -/

/-- Centered signed balance `B(m, z) = (m + 2) - 2 * z ∈ Int`. -/
def balAt (m z : Nat) : Int :=
  ((m : Nat) : Int) + 2 - 2 * ((z : Nat) : Int)

/-- Centered signed balance along the orbit `(T, r)` at step `k` (layer `T + k`). -/
def bal (T r k : Nat) : Int :=
  balAt (T + k) (run T r k)

/-- Signed `±1` quotient symbol `2 * bit m z - 1`. -/
def sgnBit (m z : Nat) : Int :=
  2 * ((bit m z : Nat) : Int) - 1

/-- Weighted `±1` exponential sum `∑_{j=1}^h (2 b_j - 1) (T + j) 2^{h - j}`. -/
def signedSum : Nat → List Nat → Int
  | _, [] => 0
  | T, b :: u =>
    (2 * ((b : Nat) : Int) - 1) * ((T + 1 : Nat) : Int) * ((2 ^ u.length : Nat) : Int) +
    signedSum (T + 1) u

/-- Parity lock: `balAt m z` always has the same parity as the layer `m`. -/
theorem balAt_parity (m z : Nat) :
    ∃ q : Int, balAt m z - ((m : Nat) : Int) = 2 * q := by
  refine ⟨1 - ((z : Nat) : Int), ?_⟩
  unfold balAt
  omega

/-- Mirror anti-symmetry: reflecting `z ↦ (m + 2) - z` negates `balAt`. -/
theorem balAt_mirror {m z : Nat} (hz : z ≤ m + 2) :
    balAt m (m + 2 - z) = - balAt m z := by
  unfold balAt
  omega

/-- Center trichotomy at `{+1, 0, -1}` for any positive valid state `1 ≤ z ≤ m`. -/
theorem bal_center_trichotomy {m z : Nat} (_hm : 2 ≤ m) (hz1 : 1 ≤ z) (hzm : z ≤ m) :
    (balAt m z = 1 ↔ (2 * z) % (m + 1) = 0) ∧
    (balAt m z = 0 ↔ (2 * z) % (m + 1) = 1) ∧
    (balAt m z = -1 ↔ m + 1 ≤ 2 * z ∧ (2 * z) % (m + 1) = 2) := by
  unfold balAt
  refine ⟨?_, ?_, ?_⟩
  · by_cases hlt : 2 * z < m + 1
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases hlt : 2 * z < m + 1
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · by_cases hlt : 2 * z < m + 1
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- Modulo-free `±1` greedy balancing recurrence prior to termination (`bal T r k ≠ 1`). -/
theorem bal_step {T r k : Nat} (hrT : r ≤ T)
    (_hpos : 1 ≤ run T r k) (halive : bal T r k ≠ 1) :
    (2 ≤ bal T r k → sgnBit (T + k) (run T r k) = -1) ∧
    (bal T r k ≤ 0 → sgnBit (T + k) (run T r k) = 1) ∧
    bal T r (k + 1) =
      2 * bal T r k + sgnBit (T + k) (run T r k) * ((T + k + 1 : Nat) : Int) := by
  have hle : run T r k ≤ T + k := run_le_layer hrT k
  unfold bal balAt at halive
  unfold bal balAt sgnBit bit
  have hrun_succ : run T r (k + 1) = (2 * run T r k) % (T + k + 1) := rfl
  rw [hrun_succ, show T + (k + 1) = T + k + 1 by omega]
  by_cases hlt : 2 * run T r k < T + k + 1
  · simp only [hlt, ↓reduceIte, Nat.mod_eq_of_lt hlt]
    refine ⟨fun _ => by omega, fun h => by omega, ?_⟩
    omega
  · simp only [hlt, ↓reduceIte]
    have hneq : 2 * run T r k ≠ T + k + 1 := by omega
    have hmod : (2 * run T r k) % (T + k + 1) = 2 * run T r k - (T + k + 1) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    refine ⟨fun h => by omega, fun _ => by omega, ?_⟩
    omega

/-- Folded tent law for `|bal|`: holds at every step before termination (`bal T r k ≠ 1`),
    including across unit visits (`bal = 0`) and mirror deaths (`bal = -1`). -/
theorem natAbs_bal_step {T r k : Nat} (hrT : r ≤ T)
    (hpos : 1 ≤ run T r k) (halive : bal T r k ≠ 1) :
    (bal T r (k + 1)).natAbs =
      (2 * ((bal T r k).natAbs : Int) - ((T + k + 1 : Nat) : Int)).natAbs := by
  obtain ⟨hge2, hle0, hrec⟩ := bal_step hrT hpos halive
  rw [hrec]
  by_cases h2 : 2 ≤ bal T r k
  · rw [hge2 h2]; omega
  · have h0 : bal T r k ≤ 0 := by omega
    rw [hle0 h0]; omega

/-- Universal algebraic bridge between `signedSum T w` and `weight T w = T * C(w) + D(w)`. -/
theorem signedSum_eq_weight (T : Nat) (w : List Nat) :
    signedSum T w =
      2 * ((weight T w : Nat) : Int) -
      (((T + 2 : Nat) : Int) * ((2 ^ w.length : Nat) : Int) -
        ((T + w.length + 2 : Nat) : Int)) := by
  induction w generalizing T with
  | nil =>
    simp [signedSum, weight, Cw, Dw]
  | cons b u ih =>
    rw [signedSum, ih (T + 1)]
    have hw : weight T (b :: u) = b * (T + 1) * 2 ^ u.length + weight (T + 1) u := by
      unfold weight
      simp only [Cw, Dw]
      grind
    have hpow : 2 ^ (u.length + 1) = 2 * 2 ^ u.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hw, List.length_cons, hpow]
    push_cast
    grind

/-- **Universal `±1` Exponential Sum Identity**:
    Along any orbit `(T, r)` (`r ≤ T`), `bal T r h = 2^h * bal T r 0 + signedSum T (bits T r h)`. -/
theorem bal_eq_signedSum {T r : Nat} (hrT : r ≤ T) (h : Nat) :
    bal T r h =
      ((2 ^ h : Nat) : Int) * bal T r 0 + signedSum T (bits T r h) := by
  have haff := run_affine T r h hrT
  have hlen : (bits T r h).length = h := bits_length T r h
  have hw : weight T (bits T r h) + run T r h = 2 ^ h * r := by
    unfold weight
    rw [Nat.mul_comm T]
    omega
  rw [signedSum_eq_weight, hlen]
  unfold bal balAt
  simp only [Nat.add_zero, run]
  have hw_int : ((weight T (bits T r h) : Nat) : Int) =
      ((2 ^ h : Nat) : Int) * ((r : Nat) : Int) - ((run T r h : Nat) : Int) := by
    omega
  rw [hw_int]
  grind

/-- Prepending the unit-entry bit `b_s = 1` at layer `s` (`T = s - 1`) makes the total
    `±1` sum over `[s, s + k]` identically equal to `bal s 1 k`! -/
theorem unit_segment_signedSum {s : Nat} (hs : 1 ≤ s) (k : Nat) :
    signedSum (s - 1) (1 :: bits s 1 k) = bal s 1 k := by
  rw [signedSum, show s - 1 + 1 = s by omega, bits_length, bal_eq_signedSum hs k]
  unfold bal balAt
  simp only [Nat.add_zero, run]
  grind

/-- **Mainline B / §06 Unit-Return Balance Theorem**:
    For `s ≥ 2` and `h ≥ 1` (`t = s + h`), the greedy orbit from `(s, 1)` lands on `1`
    at layer `t` if and only if the `±1` weighted sum `∑_{j=s}^{t-1} (2 b_j - 1) j 2^{t-1-j}` vanishes! -/
theorem unit_return_balance_iff {s h : Nat} (hs : 2 ≤ s) (hh : 1 ≤ h) :
    run s 1 h = 1 ↔
      signedSum (s - 1) (1 :: bits s 1 (h - 1)) = 0 := by
  rw [unit_segment_signedSum (by omega) (h - 1)]
  have hrun : run s 1 h = (2 * run s 1 (h - 1)) % (s + (h - 1) + 1) := by
    have hstep : run s 1 ((h - 1) + 1) = (2 * run s 1 (h - 1)) % (s + (h - 1) + 1) := rfl
    rwa [show (h - 1) + 1 = h by omega] at hstep
  by_cases hz : run s 1 (h - 1) = 0
  · rw [hrun, hz]
    unfold bal balAt
    simp
    omega
  · have hpos : 1 ≤ run s 1 (h - 1) := by omega
    have hle : run s 1 (h - 1) ≤ s + (h - 1) := run_le_layer (by omega) (h - 1)
    have htri := (bal_center_trichotomy (m := s + (h - 1)) (z := run s 1 (h - 1))
      (by omega) hpos hle).2.1
    rw [hrun]
    exact htri.symm

/-- **Unit-to-Zero Balance Theorem**:
    If `(s, 1)` is still positive at step `h - 1`, it terminates (`run s 1 h = 0`) at layer `s + h`
    if and only if `∑_{j=s}^{s+h-1} (2 b_j - 1) j 2^{s+h-1-j} = +1`. -/
theorem unit_zero_balance_iff {s h : Nat} (hs : 2 ≤ s) (hh : 1 ≤ h)
    (hpos : 1 ≤ run s 1 (h - 1)) :
    run s 1 h = 0 ↔
      signedSum (s - 1) (1 :: bits s 1 (h - 1)) = 1 := by
  rw [unit_segment_signedSum (by omega) (h - 1)]
  have hrun : run s 1 h = (2 * run s 1 (h - 1)) % (s + (h - 1) + 1) := by
    have hstep : run s 1 ((h - 1) + 1) = (2 * run s 1 (h - 1)) % (s + (h - 1) + 1) := rfl
    rwa [show (h - 1) + 1 = h by omega] at hstep
  have hle : run s 1 (h - 1) ≤ s + (h - 1) := run_le_layer (by omega) (h - 1)
  have htri := (bal_center_trichotomy (m := s + (h - 1)) (z := run s 1 (h - 1))
    (by omega) hpos hle).1
  rw [hrun]
  exact htri.symm

/-- **Even Sign-Change Parity on Direct Unit-to-Zero Segments**:
    Starting at `bal s 1 0 = +s > 0`, any terminating segment (`run s 1 h = 0` at first zero `h`)
    ends at `bal s 1 (h - 1) = +1 > 0` without ever hitting `bal = 0` (`z = 1`) if there is
    no intermediate unit visit; in particular both endpoints are strictly positive! -/
theorem unit_first_zero_endpoints_pos {s h : Nat} (hs : 2 ≤ s) (hh : 1 ≤ h)
    (hpos : 1 ≤ run s 1 (h - 1)) (hz : run s 1 h = 0)
    (hno_unit : ∀ j, 1 ≤ j → j < h → run s 1 j ≠ 1) :
    0 < bal s 1 0 ∧ 0 < bal s 1 (h - 1) ∧
      ∀ k, k + 1 < h → bal s 1 k ≠ 0 := by
  have hb0 : bal s 1 0 = ((s : Nat) : Int) := by
    unfold bal balAt; simp only [Nat.add_zero, run]; omega
  have hbh : bal s 1 (h - 1) = 1 := by
    rw [← unit_segment_signedSum (by omega) (h - 1)]
    exact (unit_zero_balance_iff hs hh hpos).mp hz
  refine ⟨by omega, by omega, ?_⟩
  intro k hk hbk0
  have hpos_k : 1 ≤ run s 1 k := by
    apply Classical.byContradiction
    intro hnot
    have hk0 : run s 1 k = 0 := by omega
    have hzero_end := zero_at_of_dies_of_le hk0 (show k ≤ h - 1 by omega)
    omega
  have hle_k : run s 1 k ≤ s + k := run_le_layer (by omega) k
  have htri := (bal_center_trichotomy (m := s + k) (z := run s 1 k)
    (by omega) hpos_k hle_k).2.1
  have hone : run s 1 (k + 1) = 1 := htri.mp hbk0
  exact hno_unit (k + 1) (by omega) hk hone

end RumorH1.Balance
