import H1Window

/-!
# A177356 H1 — round 3

Three-step restart for the window in `H1Window.lean`.

The window is `4*x < t+2` and `t+3 <= 8*x`.  In terms of `m = t+3` and
`r = 8*x - m`, the next three quotients are `0, 0, 1`; the state after three
steps is `(m, r)` with `0 <= r < m-2` and `8 | m+r`.

This file proves the three-step evaluation and the equivalence of the window
formulation with the reversed `(m,r)` formulation.  It does not prove that
orbits terminate and does not modify `H1Window.lean`.
-/

namespace RumorH1.Return

open RumorH1 RumorH1.Window

/-- Membership in the narrow window at absolute layer `t`, for cutoff `K`. -/
def WindowState (K t x : Nat) : Prop :=
  K ≤ t ∧ 0 < x ∧ x ≤ t ∧ 4*x < t+2 ∧ t+3 ≤ 8*x

/-- Three steps from a window state give `r = 8*x - (t+3)` at absolute layer
`m = t+3`.  Endpoint `r=0` is included. -/
theorem three_step_window {K t x : Nat} (h : WindowState K t x) :
    run t x 3 = 8*x - (t+3) := by
  rcases h with ⟨_, hx0, hxt, hlo, hhi⟩
  -- First step: doubling does not wrap.
  have h1 : (2*x) % (t+1) = 2*x := Nat.mod_eq_of_lt (by omega)
  -- Second step: doubling again does not wrap.
  have h2 : run t x 2 = 4*x := by
    rw [run_two, h1]
    have h4 : 2*(2*x) = 4*x := by omega
    rw [h4, Nat.mod_eq_of_lt hlo]
  -- Third step: exactly one subtraction of the modulus.
  have h3 : run t x 3 = (2*(4*x)) % (t+3) := by
    change (2 * run t x 2) % (t + 3) = _
    rw [h2]
  rw [h3, show 2*(4*x) = 8*x by omega, Nat.mod_eq_sub_mod hhi,
      Nat.mod_eq_of_lt (by omega)]

/-- The transformed formulation: every valid `(m,r)` kills its reconstructed
window seed `x = (m+r)/8` in layer `t = m-3`. -/
def NarrowR (K : Nat) : Prop :=
  ∀ m r : Nat, max (K+3) 4 ≤ m → r < m-2 → 8 ∣ (m+r) →
    Dies (m-3) ((m+r)/8)

/-- Reconstruct a window state from valid `(m,r)` data and verify both the
window inequalities and the three-step result. -/
theorem windowState_of_R_data {K m r : Nat}
    (hm : max (K+3) 4 ≤ m) (hr : r < m-2) (hd : 8 ∣ (m+r)) :
    WindowState K (m-3) ((m+r)/8) ∧
      run (m-3) ((m+r)/8) 3 = r ∧
      8 * ((m+r)/8) = m+r := by
  rcases hd with ⟨q, hq⟩
  have hm4 : 4 ≤ m := by omega
  have hmK : K+3 ≤ m := by omega
  have hmq : m + r = 8*q := hq
  have hqpos : 0 < q := by omega
  have hqm : q ≤ m-3 := by omega
  have hlo : 4*q < (m-3)+2 := by omega
  have hhi : (m-3)+3 ≤ 8*q := by omega
  have hdiv : (m+r)/8 = q := by omega
  have hws : WindowState K (m-3) q := by
    refine ⟨by omega, hqpos, hqm, ?_, ?_⟩ <;> omega
  refine ⟨hdiv ▸ hws, ?_, ?_⟩
  · rw [hdiv]
    have h3 := three_step_window hws
    rw [h3]
    omega
  · rw [hdiv]
    exact hq.symm

/-- Equivalence of the original window formulation and the reversed `(m,r)`
description.  Both are merely reformulations; neither asserts termination. -/
theorem narrow_iff_R (K : Nat) : Narrow K ↔ NarrowR K := by
  constructor
  · intro H m r hm hr hd
    obtain ⟨hws, _, _⟩ := windowState_of_R_data (K := K) (m := m) (r := r) hm hr hd
    rcases hws with ⟨htK, hx0, hxt, hlo, hhi⟩
    exact H (m-3) ((m+r)/8) htK hx0 hxt hlo hhi
  · intro H t x htK hx0 hxt hlo hhi
    let m := t+3
    let r := 8*x - m
    have hm : max (K+3) 4 ≤ m := by
      have ht3 : 3 ≤ t := by omega
      omega
    have hr : r < m-2 := by
      have : 8*x < 2*m := by omega
      omega
    have hsum : m + r = 8*x := by
      have : m ≤ 8*x := by omega
      omega
    have hd : 8 ∣ (m+r) := ⟨x, by omega⟩
    have hres := H m r hm hr hd
    have htm : m-3 = t := by omega
    have hxq : (m+r)/8 = x := by omega
    rwa [htm, hxq] at hres

/-- Endpoint check: `r=0` is allowed and means `8 | m`, `x = m/8`, and the
three-step result is zero.  It is included by the equivalence, not excluded as
a boundary case. -/
theorem endpoint_r_zero {K m : Nat}
    (hm : max (K+3) 4 ≤ m) (h8 : 8 ∣ m) :
    WindowState K (m-3) (m/8) ∧ run (m-3) (m/8) 3 = 0 := by
  have hd : 8 ∣ (m+0) := by simpa using h8
  obtain ⟨hws, hrun, _⟩ := windowState_of_R_data (K := K) (m := m) (r := 0) hm (by omega) hd
  have hx : (m+0)/8 = m/8 := by simp
  rw [hx] at hws hrun
  exact ⟨hws, hrun⟩

/-- The `001` window reduction is still equivalent to the full local H1
statement of `H1Window`; this is an equivalence, not a proof of H1. -/
theorem h1_iff_window_R (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ NarrowR K := by
  rw [← narrow_iff_R K]
  exact h1_iff_narrow K


end RumorH1.Return
