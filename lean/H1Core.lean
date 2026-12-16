import Std

namespace RumorH1

/-- Reference recursion from the task: `run n x k = Z_n(x,k)`. -/
def run (n x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => (2 * run n x k) % (n + k + 1)

/-- Two orbits that are equal at step `d` stay equal forever afterwards. -/
theorem tail_eq (n x y d : Nat) (h : run n x d = run n y d)
    (s : Nat) : run n x (d + s) = run n y (d + s) := by
  induction s with
  | zero => exact h
  | succ s ih =>
    change (2 * run n x (d + s)) % (n + (d + s) + 1) =
           (2 * run n y (d + s)) % (n + (d + s) + 1)
    rw [ih]

/-- Restarting at layer `n+1`: the state after one step in layer `n` is the
initial state of layer `n+1`. -/
theorem restart (n u k : Nat) :
    run n u (k + 1) = run (n + 1) (2 * u % (n + 1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (2 * run n u (k + 1)) % (n + (k + 1) + 1) =
           (2 * run (n + 1) (2 * u % (n + 1)) k) % (n + 1 + k + 1)
    rw [ih,
        show n + (k + 1) + 1 = n + 1 + k + 1 by omega]

example : run 56 17 10 = 38 ∧ run 56 52 10 = 38 := by decide

/-! ## L1: zero absorption and transfer of termination -/

/-- `Dies n x` means that the orbit of `x` in layer `n` reaches zero. -/
def Dies (n x : Nat) : Prop := ∃ k, run n x k = 0

/-- Once an orbit is zero it stays zero forever (zero is absorbing). -/
theorem zero_stays (n x t s : Nat) (h : run n x t = 0) :
    run n x (t + s) = 0 := by
  induction s with
  | zero => simpa using h
  | succ s ih =>
    rw [Nat.add_succ, run, ih]
    simp

/-- The identically zero orbit is absorbing from the start. -/
theorem run_zero (n k : Nat) : run n 0 k = 0 := by
  simpa using zero_stays n 0 0 k rfl

/-- If `y` dies at or before `d`, then at time `d` it is already zero. -/
theorem zero_at_of_dies_of_le {n y t d : Nat} (ht : run n y t = 0) (h : t ≤ d) :
    run n y d = 0 := by
  have hd : d = t + (d - t) := by omega
  rw [hd]
  exact zero_stays n y t (d - t) ht

/-- L1: if two orbits coincide at step `d` and `y` dies, then `x` dies.
Both orders of the death time of `y` relative to `d` are handled. -/
theorem dies_of_merge {n x y d : Nat} (h : run n x d = run n y d) (hy : Dies n y) :
    Dies n x := by
  rcases hy with ⟨t, ht⟩
  rcases Nat.le_total d t with hdt | htd
  · -- `y` dies after (or at) the merge step: follow its tail.
    refine ⟨t, ?_⟩
    have hts : t = d + (t - d) := by omega
    rw [hts, tail_eq n x y d h (t - d)]
    rw [← hts]
    exact ht
  · -- `y` is already zero by step `d`; `x` is zero at step `d`.
    refine ⟨d, ?_⟩
    have hyd : run n y d = 0 := zero_at_of_dies_of_le ht htd
    rw [h, hyd]

/-- Meeting the zero orbit is exactly arriving at zero. -/
theorem dies_of_merge_zero {n x d : Nat} (h : run n x d = 0) : Dies n x :=
  ⟨d, h⟩

/-! ## L2: predecessors, odd layers, and the even boundary -/

/-- Predecessor transfer (restart): if `x = 2u mod n` and the earlier-layer
orbit of `u` dies, then the layer-`n` orbit of `x` dies. -/
theorem dies_of_predecessor {n u x : Nat} (hn : 1 ≤ n) (hx : x = 2 * u % n)
    (hu : Dies (n - 1) u) : Dies n x := by
  rcases hu with ⟨t, ht⟩
  -- `u > 0`, otherwise `run (n-1) u 0 = 0 = u`, contradicting positivity below.
  -- The witness `t` cannot be zero when `u > 0`.
  by_cases hzero : u = 0
  · subst hzero
    have hx0 : x = 0 := by simp [hx, Nat.zero_mod]
    exact ⟨0, by simp [hx0, run]⟩
  · have htne : t ≠ 0 := by
      intro ht0
      subst ht0
      simp [run] at ht
      exact hzero ht
    have htpos : 0 < t := Nat.pos_of_ne_zero htne
    refine ⟨t - 1, ?_⟩
    have ht' : (t - 1) + 1 = t := by omega
    have hrun : run n x (t - 1) = run (n - 1) u ((t - 1) + 1) := by
      have hr := (restart (n - 1) u (t - 1)).symm
      have hn' : n - 1 + 1 = n := by omega
      rw [hn'] at hr
      rw [← hx] at hr
      exact hr
    rw [hrun, ht', ht]

/-- Odd layer, even initial value `< n`: `u = x/2` is a predecessor. -/
theorem dies_odd_even_seed {n x : Nat} (hn : n % 2 = 1) (_hx0 : 0 < x) (hxn : x < n)
    (hxe : x % 2 = 0) (ih : Dies (n - 1) (x / 2)) : Dies n x := by
  apply dies_of_predecessor (n := n) (u := x / 2) (by omega)
  · have hx2 : 2 * (x / 2) = x := by omega
    rw [hx2]
    exact (Nat.mod_eq_of_lt hxn).symm
  · exact ih

/-- Odd layer, odd initial value `< n`: `u = (n+x)/2` is a predecessor. -/
theorem dies_odd_odd_seed {n x : Nat} (hn : n % 2 = 1) (_hx0 : 0 < x) (hxn : x < n)
    (hxo : x % 2 = 1) (ih : Dies (n - 1) ((n + x) / 2)) : Dies n x := by
  apply dies_of_predecessor (n := n) (u := (n + x) / 2) (by omega)
  · have hu2 : 2 * ((n + x) / 2) = n + x := by omega
    rw [hu2]
    symm
    calc
      (n + x) % n = (n % n + x % n) % n := Nat.add_mod n x n
      _ = (0 + x % n) % n := by rw [Nat.mod_self]
      _ = x % n := by simp
      _ = x := Nat.mod_eq_of_lt hxn
  · exact ih

/-! ### Two elementary residue lemmas -/

/-- One step of the recursion. -/
theorem run_one (n x : Nat) : run n x 1 = (2 * x) % (n + 1) := rfl

/-- Two steps of the recursion. -/
theorem run_two (n x : Nat) :
    run n x 2 = (2 * ((2 * x) % (n + 1))) % (n + 2) := rfl

/-- `(a + b) % b = a` when `a < b`. -/
theorem add_mod_eq_of_lt {a b : Nat} (h : a < b) : (a + b) % b = a := by
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt h, Nat.mod_self]

/-- `2n % (n+1) = n-1` for `n ≥ 1`. -/
theorem two_mul_mod_succ {n : Nat} (hn : 1 ≤ n) : (2 * n) % (n + 1) = n - 1 := by
  have h : 2 * n = (n - 1) + (n + 1) := by omega
  rw [h]
  exact add_mod_eq_of_lt (by omega)

/-- `(2n-2) % (n+2) = n-4` for `n ≥ 4`. -/
theorem two_mul_pred_mod {n : Nat} (hn : 4 ≤ n) :
    (2 * (n - 1)) % (n + 2) = n - 4 := by
  have h : 2 * (n - 1) = (n - 4) + (n + 2) := by omega
  rw [h]
  exact add_mod_eq_of_lt (by omega)

/-! ### Odd layers reduce to the previous layer -/

/-- Every layer `n ≥ 3` that is odd is solved once layer `n-1` is solved
for all positive initial values.  This is the formal version of Section 3.1. -/
theorem dies_odd_layer (n : Nat) (hn : n % 2 = 1) (hn3 : 3 ≤ n)
    (ih : ∀ u, 0 < u → u ≤ n - 1 → Dies (n - 1) u) :
    ∀ x, 0 < x → x ≤ n → Dies n x := by
  -- First handle every `0 < x < n`: both parities have a predecessor.
  have hsmall : ∀ x, 0 < x → x < n → Dies n x := by
    intro x hx0 hxn
    by_cases hxe : x % 2 = 0
    · apply dies_odd_even_seed hn hx0 hxn hxe
      apply ih (x / 2)
      · omega
      · omega
    · have hxo : x % 2 = 1 := by omega
      apply dies_odd_odd_seed hn hx0 hxn hxo
      apply ih ((n + x) / 2)
      · omega
      · omega
  intro x hx0 hxnle
  by_cases hxn : x < n
  · exact hsmall x hx0 hxn
  · -- Boundary `x = n`: step 1 agrees with `y = (n-1)/2 < n`.
    have hxeq : x = n := by omega
    rw [hxeq]
    have hypos : 0 < (n - 1) / 2 := by omega
    have hylt : (n - 1) / 2 < n := by omega
    have hydies : Dies n ((n - 1) / 2) := hsmall ((n - 1) / 2) hypos hylt
    have h2y : 2 * ((n - 1) / 2) = n - 1 := by omega
    have hrunN : run n n 1 = n - 1 := by
      rw [run_one]
      exact two_mul_mod_succ (by omega)
    have hrunY : run n ((n - 1) / 2) 1 = n - 1 := by
      rw [run_one, h2y, Nat.mod_eq_of_lt (by omega)]
    exact dies_of_merge (by rw [hrunN, hrunY]) hydies

/-! ### The even-layer boundary `x = n` merges in two steps -/

/-- The partner of `x = n` in an even layer `n ≥ 4`:
with `r = (n-4)/2`, take `r/2` if `r` is even and `(r+n+1)/2` if `r` is odd. -/
def boundaryPartner (n : Nat) : Nat :=
  let r := (n - 4) / 2
  if r % 2 = 0 then r / 2 else (r + n + 1) / 2

/-- First-step residue of the boundary partner is `r = (n-4)/2`. -/
theorem boundaryPartner_step1 {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    run n (boundaryPartner n) 1 = (n - 4) / 2 := by
  have hrlt : (n - 4) / 2 < n + 1 := by omega
  unfold boundaryPartner
  dsimp only
  rw [run_one]
  split
  · rename_i hpar
    have h2 : 2 * ((n - 4) / 2 / 2) = (n - 4) / 2 := by omega
    rw [h2, Nat.mod_eq_of_lt hrlt]
  · rename_i hpar
    have h2 : 2 * (((n - 4) / 2 + n + 1) / 2) = (n - 4) / 2 + n + 1 := by omega
    rw [h2]
    rw [show (n - 4) / 2 + n + 1 = (n - 4) / 2 + (n + 1) by omega]
    exact add_mod_eq_of_lt hrlt

/-- The boundary partner is a legal earlier initial value: `y < n`. -/
theorem boundaryPartner_lt {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    boundaryPartner n < n := by
  unfold boundaryPartner
  dsimp only
  split <;> omega

/-- Two steps of the boundary seed `x = n` give `n-4`. -/
theorem boundary_self_two {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    run n n 2 = n - 4 := by
  rw [run_two]
  have h1 : (2 * n) % (n + 1) = n - 1 := two_mul_mod_succ (by omega)
  rw [h1]
  exact two_mul_pred_mod h4

/-- Two steps of the boundary partner also give `n-4`. -/
theorem boundaryPartner_two {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    run n (boundaryPartner n) 2 = n - 4 := by
  have hr2 : 2 * ((n - 4) / 2) = n - 4 := by omega
  have hstep : (2 * boundaryPartner n) % (n + 1) = (n - 4) / 2 := by
    have hh := boundaryPartner_step1 hn h4
    rw [run_one] at hh
    exact hh
  rw [run_two, hstep, hr2, Nat.mod_eq_of_lt (by omega)]

/-- L2 boundary: for even `n ≥ 4`, `x = n` merges with the earlier seed
`boundaryPartner n < n` at step 2. -/
theorem boundary_merge_two {n : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) :
    boundaryPartner n < n ∧ run n n 2 = run n (boundaryPartner n) 2 := by
  constructor
  · exact boundaryPartner_lt hn h4
  · rw [boundary_self_two hn h4, boundaryPartner_two hn h4]

/-! ## L3: conditional reduction to the merge hypothesis -/

/-- Any positive even `x < n` dies as soon as `x/2` dies in layer `n-1`. -/
theorem dies_even_of_prev {n x : Nat} (hx0 : 0 < x) (hxn : x < n)
    (hxe : x % 2 = 0) (ih : Dies (n - 1) (x / 2)) : Dies n x := by
  have hx2 : 2 * (x / 2) = x := by omega
  apply dies_of_predecessor (n := n) (u := x / 2) (by omega)
  · rw [hx2]
    exact (Nat.mod_eq_of_lt hxn).symm
  · exact ih

/-- **L3, conditional reduction.**  Assume
* `hbase`: all layers `n ≤ 54` die for every legal initial value;
* `hmerge`: for every even `n > 54` and every odd `x < n`, the orbit of `x`
  meets at some step `d ≥ 1` an earlier orbit `y < n` with either `y` even
  or `y < x`.
Then the local H1 statement holds for every `n`: every `0 < x ≤ n` dies.

The merge hypothesis itself is NOT proved here. -/
theorem h1_of_base_and_merge
    (hbase : ∀ n x, n ≤ 54 → 0 < x → x ≤ n → Dies n x)
    (hmerge : ∀ n, 54 < n → n % 2 = 0 → ∀ x, 1 ≤ x → x < n → x % 2 = 1 →
      ∃ d y, 1 ≤ d ∧ y < n ∧ (2 ∣ y ∨ y < x) ∧ run n x d = run n y d)
    : ∀ n x, 0 < x → x ≤ n → Dies n x := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ x, 0 < x → x ≤ n → Dies n x) n ?_
  intro n ih x hx0 hxle
  by_cases hsmalln : n ≤ 54
  · exact hbase n x hsmalln hx0 hxle
  · have hn54 : 54 < n := by omega
    by_cases hneven : n % 2 = 0
    · -- Even layer above the base range.
      -- (1) Every positive even `x < n` comes from layer `n-1`.
      have heven_lt : ∀ z, 0 < z → z < n → z % 2 = 0 → Dies n z := by
        intro z hz0 hzn hze
        exact dies_even_of_prev hz0 hzn hze
          (ih (n - 1) (by omega) (z / 2) (by omega) (by omega))
      -- (2) Odd `x < n`: strong induction on `x` using the merge hypothesis.
      have hodd_lt : ∀ z, 0 < z → z < n → z % 2 = 1 → Dies n z := by
        intro z
        refine Nat.strongRecOn
          (motive := fun z => 0 < z → z < n → z % 2 = 1 → Dies n z) z ?_
        intro z ihz hz0 hzn hzo
        rcases hmerge n hn54 hneven z (by omega) hzn hzo with
          ⟨d, y, hd, hylt, hyearlier, hrun⟩
        have hy_dies : Dies n y := by
          by_cases hyzero : y = 0
          · rw [hyzero]
            exact ⟨0, by simp [run]⟩
          · have hypos : 0 < y := Nat.pos_of_ne_zero hyzero
            by_cases hyeven : y % 2 = 0
            · exact heven_lt y hypos hylt hyeven
            · have hyodd : y % 2 = 1 := by omega
              rcases hyearlier with hydiv | hyltx
              · have hyeven' : y % 2 = 0 := by
                  rcases hydiv with ⟨k, hk⟩
                  omega
                exact absurd hyeven' hyeven
              · exact ihz y hyltx hypos hylt hyodd
        exact dies_of_merge hrun hy_dies
      -- (3) Dispatch on `x < n` or `x = n`.
      by_cases hxn : x < n
      · by_cases hxe : x % 2 = 0
        · exact heven_lt x hx0 hxn hxe
        · have hxo : x % 2 = 1 := by omega
          exact hodd_lt x hx0 hxn hxo
      · have hxeq : x = n := by omega
        rw [hxeq]
        have hn4 : 4 ≤ n := by omega
        have hboundary := boundary_merge_two hneven hn4
        rcases hboundary with ⟨hypartn, hrun2⟩
        have hy_dies : Dies n (boundaryPartner n) := by
          by_cases hyzero : boundaryPartner n = 0
          · rw [hyzero]
            exact ⟨0, by simp [run]⟩
          · have hypos : 0 < boundaryPartner n := Nat.pos_of_ne_zero hyzero
            by_cases hyeven : boundaryPartner n % 2 = 0
            · exact heven_lt _ hypos hypartn hyeven
            · have hyodd : boundaryPartner n % 2 = 1 := by omega
              exact hodd_lt _ hypos hypartn hyodd
        exact dies_of_merge hrun2 hy_dies
    · -- Odd layer: reduce every value to layer `n-1`.
      have hnod : n % 2 = 1 := by omega
      exact dies_odd_layer n hnod (by omega)
        (fun u hu0 hule => ih (n - 1) (by omega) u hu0 hule) x hx0 hxle

/-! ## Round 2: image sets and the bounded merge predicate -/

/-- Predicate "`v` is a residue at step `s` of some initial value `0,1,...,n`". -/
def Aset (n s v : Nat) : Prop :=
  ∃ x, x ≤ n ∧ run n x s = v

/-- Predicate "`v` is a residue at step `s` of an even initial value `< n`". -/
def Eset (n s v : Nat) : Prop :=
  ∃ x, x < n ∧ x % 2 = 0 ∧ run n x s = v

/-- The initial values whose merge time enters `M(n)`: odd `x < n`, or `x = n`. -/
def Fresh (n x : Nat) : Prop :=
  (x < n ∧ x % 2 = 1) ∨ x = n

/-- Precedence order in an even layer: even values `< n` come before every fresh
value, and odd values come in increasing numerical order before `n`. -/
def Earlier (n y x : Nat) : Prop :=
  y < n ∧ (x = n ∨ y % 2 = 0 ∨ (y % 2 = 1 ∧ y < x))

/-- Bounded version of `M(n) ≤ s`: every fresh seed already equals some earlier
seed at step `s` (equivalently its first merge time is `≤ s`). -/
def MLe (n s : Nat) : Prop :=
  ∀ x, Fresh n x → ∃ y, Earlier n y x ∧ run n x s = run n y s

/-- **Image-set equivalence.** `A_n(s) = E_n(s)` iff every fresh seed has already
met an earlier (possibly another fresh, eventually even) seed by step `s`:
`M(n) ≤ s ↔ A_n(s) = E_n(s)`. -/
theorem Aset_eq_Eset_iff_MLe (n s : Nat) :
    (∀ v, Aset n s v ↔ Eset n s v) ↔ MLe n s := by
  constructor
  · -- Forward: every fresh seed's residue at `s` is attained by an even seed.
    intro h x hx
    have hxA : Aset n s (run n x s) := by
      refine ⟨x, ?_, rfl⟩
      rcases hx with ⟨hxlt, _⟩ | rfl
      · omega
      · exact Nat.le_refl x
    rcases (h _).mp hxA with ⟨e, hen, heven, hes⟩
    refine ⟨e, ⟨hen, ?_⟩, hes.symm⟩
    rcases hx with ⟨hxlt, hxodd⟩ | hxn
    · exact Or.inr (Or.inl heven)
    · exact Or.inl hxn
  · -- Backward: induct on `x`; an odd earlier seed is numerically smaller.
    intro hM
    intro v
    constructor
    · rintro ⟨x, hxle, rfl⟩
      have aux : ∀ x, x ≤ n → ∃ e, e < n ∧ e % 2 = 0 ∧ run n x s = run n e s := by
        intro x
        refine Nat.strongRecOn
          (motive := fun x => x ≤ n → ∃ e, e < n ∧ e % 2 = 0 ∧ run n x s = run n e s) x ?_
        intro x ih hxle
        by_cases hxeven : x < n ∧ x % 2 = 0
        · exact ⟨x, hxeven.1, hxeven.2, rfl⟩
        · have hxFresh : Fresh n x := by
            unfold Fresh
            by_cases hxlt : x < n
            · left
              constructor
              · exact hxlt
              · omega
            · right
              omega
          rcases hM x hxFresh with ⟨y, hyearlier, hxy⟩
          rcases hyearlier with ⟨hyn, hcase⟩
          by_cases hyeven : y % 2 = 0
          · exact ⟨y, hyn, hyeven, hxy⟩
          · have hyodd : y % 2 = 1 := by omega
            have hyx : y < x := by
              rcases hcase with hxn | hyev | ⟨_, hylt⟩
              · omega
              · exact absurd hyev hyeven
              · exact hylt
            rcases ih y hyx (by omega) with ⟨e, hen, heven, hye⟩
            exact ⟨e, hen, heven, hxy.trans hye⟩
      rcases aux x hxle with ⟨e, hen, heven, hres⟩
      exact ⟨e, hen, heven, hres.symm⟩
    · rintro ⟨e, hen, heven, rfl⟩
      exact ⟨e, by omega, rfl⟩

/-! ### Bounded absolute-layer termination predicate and its recurrence -/

/-- Restarting an identified remainder: if `x = 2u % n`, then `k` steps from
`x` in layer `n` equal `k+1` steps from `u` in layer `n-1`. -/
theorem run_eq_prev_of_mod {n u x k : Nat} (hn : 1 ≤ n) (hx : x = 2 * u % n) :
    run n x k = run (n - 1) u (k + 1) := by
  rw [hx]
  have hr := (restart (n - 1) u k).symm
  have hn' : n - 1 + 1 = n := by omega
  rw [hn'] at hr
  exact hr

/-- `DeadBy n A`: every positive initial value of layer `n` is zero by the
absolute layer `A` (i.e. at step `A-n`).  This avoids extending `Nat` by `∞`. -/
def DeadBy (n A : Nat) : Prop :=
  ∀ x, 1 ≤ x → x ≤ n → run n x (A - n) = 0

/-- **Odd layer recurrence (predicate form).** For odd `n ≥ 3` and `A ≥ n`,
`DeadBy n A ↔ DeadBy (n-1) A`.  Thus passing from `n-1` to odd `n` never
changes the latest zero absolute layer. -/
theorem deadBy_odd {n A : Nat} (hn : n % 2 = 1) (hn3 : 3 ≤ n) (hA : n ≤ A) :
    DeadBy n A ↔ DeadBy (n - 1) A := by
  have hn1 : 1 ≤ n := by omega
  have hsuc : A - (n - 1) = (A - n) + 1 := by omega
  constructor
  · intro h u hu1 hule
    rw [hsuc]
    let x := 2 * u % n
    have hr := run_eq_prev_of_mod (n := n) (u := u) (x := x) (k := A - n) hn1 rfl
    rw [← hr]
    have hxlt : x < n := Nat.mod_lt _ (by omega)
    by_cases hx0 : x = 0
    · rw [hx0]
      exact run_zero n (A - n)
    · exact h x (by omega) (by omega)
  · intro h
    have hsmall : ∀ z, 1 ≤ z → z < n → run n z (A - n) = 0 := by
      intro z hz1 hzlt
      by_cases hze : z % 2 = 0
      · let u := z / 2
        have hu1 : 1 ≤ u := by omega
        have hule : u ≤ n - 1 := by omega
        have hzu : z = 2 * u % n := by
          have h2u : 2 * u = z := by omega
          rw [h2u]
          exact (Nat.mod_eq_of_lt hzlt).symm
        have hr := run_eq_prev_of_mod (n := n) (u := u) (x := z) (k := A - n) hn1 hzu
        rw [hr]
        have hh := h u hu1 hule
        rw [hsuc] at hh
        exact hh
      · have hzo : z % 2 = 1 := by omega
        let u := (n + z) / 2
        have hu1 : 1 ≤ u := by omega
        have hule : u ≤ n - 1 := by omega
        have hzu : z = 2 * u % n := by
          have h2u : 2 * u = n + z := by omega
          rw [h2u]
          symm
          calc
            (n + z) % n = (n % n + z % n) % n := Nat.add_mod n z n
            _ = (0 + z % n) % n := by rw [Nat.mod_self]
            _ = z % n := by simp
            _ = z := Nat.mod_eq_of_lt hzlt
        have hr := run_eq_prev_of_mod (n := n) (u := u) (x := z) (k := A - n) hn1 hzu
        rw [hr]
        have hh := h u hu1 hule
        rw [hsuc] at hh
        exact hh
    intro x hx1 hxle
    by_cases hxlt : x < n
    · exact hsmall x hx1 hxlt
    · have hxeq : x = n := by omega
      rw [hxeq]
      let y := (n - 1) / 2
      have hy1 : 1 ≤ y := by omega
      have hylt : y < n := by omega
      have hsy : run n y (A - n) = 0 := hsmall y hy1 hylt
      by_cases hs0 : A - n = 0
      · rw [hs0] at hsy
        simp [run] at hsy
        omega
      · have hs_eq : A - n = 1 + (A - n - 1) := by omega
        rw [hs_eq]
        have h2y : 2 * y = n - 1 := by omega
        have hN1 : run n n 1 = n - 1 := by
          rw [run_one]
          exact two_mul_mod_succ hn1
        have hY1 : run n y 1 = n - 1 := by
          rw [run_one, h2y, Nat.mod_eq_of_lt (by omega)]
        have hsame : run n n 1 = run n y 1 := hN1.trans hY1.symm
        rw [tail_eq n n y 1 hsame (A - n - 1)]
        rwa [show 1 + (A - n - 1) = A - n by omega]

/-- **Even layer recurrence (predicate form).** For even `n ≥ 2` and `A ≥ n`,
`DeadBy n A ↔ DeadBy (n-1) A ∧ MLe n (A-n)`.  The second conjunct is exactly
`A_n(A-n) = E_n(A-n)`, i.e. `M(n) ≤ A-n`; equivalently `A ≥ n + M(n)`. -/
theorem deadBy_even {n A : Nat} (hn : n % 2 = 0) (hn2 : 2 ≤ n) (hA : n ≤ A) :
    DeadBy n A ↔ DeadBy (n - 1) A ∧ MLe n (A - n) := by
  have hn1 : 1 ≤ n := by omega
  have hsuc : A - (n - 1) = (A - n) + 1 := by omega
  constructor
  · intro hD
    constructor
    · -- Every previous-layer orbit maps to an even remainder in layer `n`.
      intro u hu1 hule
      rw [hsuc]
      let x := 2 * u % n
      have hr := run_eq_prev_of_mod (n := n) (u := u) (x := x) (k := A - n) hn1 rfl
      rw [← hr]
      have hxlt : x < n := Nat.mod_lt _ (by omega)
      by_cases hx0 : x = 0
      · rw [hx0]
        exact run_zero n (A - n)
      · exact hD x (by omega) (by omega)
    · -- At step `A-n` every fresh seed is zero, hence equals the zero seed.
      intro x hxFresh
      have hxpos : 1 ≤ x := by
        rcases hxFresh with ⟨hxlt, hxodd⟩ | hxn <;> omega
      have hxle : x ≤ n := by
        rcases hxFresh with ⟨hxlt, _⟩ | hxn
        · omega
        · omega
      have hxz : run n x (A - n) = 0 := hD x hxpos hxle
      refine ⟨0, ⟨by omega, Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [hxz, run_zero]
  · -- Backward: first all even positive seeds, then odd seeds by strong induction.
    intro hcon
    rcases hcon with ⟨hprev, hMLe⟩
    have heven_lt : ∀ z, 0 < z → z < n → z % 2 = 0 → run n z (A - n) = 0 := by
      intro z hz0 hzlt hze
      let u := z / 2
      have hu1 : 1 ≤ u := by omega
      have hule : u ≤ n - 1 := by omega
      have hzu : z = 2 * u % n := by
        have h2u : 2 * u = z := by omega
        rw [h2u]
        exact (Nat.mod_eq_of_lt hzlt).symm
      have hr := run_eq_prev_of_mod (n := n) (u := u) (x := z) (k := A - n) hn1 hzu
      rw [hr]
      have hh := hprev u hu1 hule
      rw [hsuc] at hh
      exact hh
    have hodd_lt : ∀ z, 0 < z → z < n → z % 2 = 1 → run n z (A - n) = 0 := by
      intro z
      refine Nat.strongRecOn
        (motive := fun z => 0 < z → z < n → z % 2 = 1 → run n z (A - n) = 0) z ?_
      intro z ih hz0 hzlt hzo
      have hzFresh : Fresh n z := Or.inl ⟨hzlt, hzo⟩
      rcases hMLe z hzFresh with ⟨y, hyearlier, hyz⟩
      rcases hyearlier with ⟨hyn, hcase⟩
      have hyzero : run n y (A - n) = 0 := by
        by_cases hy0 : y = 0
        · rw [hy0]
          exact run_zero n (A - n)
        · have hyp : 0 < y := Nat.pos_of_ne_zero hy0
          by_cases hye : y % 2 = 0
          · exact heven_lt y hyp hyn hye
          · have hyo : y % 2 = 1 := by omega
            have hyx : y < z := by
              rcases hcase with hzn | hyev | ⟨_, hylt⟩
              · omega
              · exact absurd hyev hye
              · exact hylt
            exact ih y hyx hyp hyn hyo
      rw [hyz]
      exact hyzero
    intro x hx1 hxle
    by_cases hxlt : x < n
    · by_cases hxe : x % 2 = 0
      · exact heven_lt x hx1 hxlt hxe
      · have hxo : x % 2 = 1 := by omega
        exact hodd_lt x hx1 hxlt hxo
    · have hxeq : x = n := by omega
      rw [hxeq]
      rcases hMLe n (Or.inr rfl) with ⟨y, ⟨hyn, _⟩, hny⟩
      have hyzero : run n y (A - n) = 0 := by
        by_cases hy0 : y = 0
        · rw [hy0]
          exact run_zero n (A - n)
        · have hyp : 0 < y := Nat.pos_of_ne_zero hy0
          by_cases hye : y % 2 = 0
          · exact heven_lt y hyp hyn hye
          · have hyo : y % 2 = 1 := by omega
            exact hodd_lt y hyp hyn hyo
      rw [hny]
      exact hyzero

/-- Even-layer recurrence written directly with the image sets `A_n`, `E_n`. -/
theorem deadBy_even_image_sets {n A : Nat} (hn : n % 2 = 0) (hn2 : 2 ≤ n) (hA : n ≤ A) :
    DeadBy n A ↔ DeadBy (n - 1) A ∧
      (∀ v, Aset n (A - n) v ↔ Eset n (A - n) v) := by
  rw [deadBy_even hn hn2 hA, Aset_eq_Eset_iff_MLe]

end RumorH1

