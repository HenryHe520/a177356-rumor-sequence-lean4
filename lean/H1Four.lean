import H1Block

/-!
# A177356 H1 — round 4

Four-step first-return branches `0010` and `0011`, and the general affine
calculus for a fixed quotient word.  The file builds on `H1Block` and does not
modify the files supplied with the task.
-/
namespace RumorH1.Four
open RumorH1 RumorH1.Window RumorH1.Return RumorH1.Block

/-- Residue after the first three steps from a window state:
`r = 8*x - (t+3)`. -/
def rem3 (t x : Nat) : Nat := 8*x - (t+3)

/-- Branch `0010`: first three quotient digits `0,0,1`, fourth quotient `0`. -/
def BranchA (K t x : Nat) : Prop :=
  WindowState K t x ∧ 2 * rem3 t x < t+4 ∧ WindowState K (t+4) (2 * rem3 t x)

/-- Branch `0011`: first three quotient digits `0,0,1`, fourth quotient `1`. -/
def BranchB (K t x : Nat) : Prop :=
  WindowState K t x ∧ t+4 ≤ 2 * rem3 t x ∧
    WindowState K (t+4) (2 * rem3 t x - (t+4))

/-- Fourth step from a window state, as a remainder modulo `t+4`. -/
theorem run_four_eq {t x : Nat} (h : WindowState K t x) :
    run t x 4 = (2 * rem3 t x) % (t+4) := by
  have h3 : run t x 3 = rem3 t x := three_step_window h
  change (2 * run t x 3) % (t + 4) = _
  rw [h3]

/-- Window upper/lower give `r < t+1`, hence `2r < 2(t+4)`. -/
theorem rem3_lt_succ {t x : Nat} (h : WindowState K t x) : rem3 t x < t+1 := by
  unfold rem3
  have hu := h.2.2.2.1
  have hl := h.2.2.2.2
  omega

/-- **Branch `0010`.**  From a window state, the fourth step is `2r`, which is
again in the window.  Steps 1,2,3 are outside; the exact affine value is
`16*x - 2*t - 6`. -/
theorem branchA_spec {K t x : Nat} (h : BranchA K t x) :
    run t x 3 = rem3 t x ∧
    run t x 4 = 2 * rem3 t x ∧
    run t x 4 = 16*x - 2*t - 6 ∧
    ¬ WindowState K (t+1) (run t x 1) ∧
    ¬ WindowState K (t+2) (run t x 2) ∧
    ¬ WindowState K (t+3) (run t x 3) ∧
    WindowState K (t+4) (run t x 4) := by
  rcases h with ⟨hW, hlt, hW4⟩
  have h3 : run t x 3 = rem3 t x := three_step_window hW
  have hr4 : run t x 4 = (2 * rem3 t x) % (t+4) := run_four_eq hW
  have hmod : (2 * rem3 t x) % (t+4) = 2 * rem3 t x := Nat.mod_eq_of_lt hlt
  have h4 : run t x 4 = 2 * rem3 t x := by rw [hr4, hmod]
  have hfirst := first_two_out hW
  have hout3 : ¬ WindowState K (t+3) (run t x 3) := by
    intro hw
    have hlower := hw.2.2.2.2
    have hupper := hW4.2.2.2.1
    rw [h3] at hlower
    unfold rem3 at hlower hupper
    omega
  refine ⟨h3, h4, ?_, hfirst.1, hfirst.2, hout3, ?_⟩
  · -- affine form
    have hl := hW.2.2.2.2
    rw [h4]
    unfold rem3
    omega
  · rwa [h4]

/-- **Branch `0011`.**  The fourth step subtracts `t+4`, i.e. `2r-(t+4)`, which
is again in the window.  The exact affine value is `16*x - 3*t - 10`. -/
theorem branchB_spec {K t x : Nat} (h : BranchB K t x) :
    run t x 3 = rem3 t x ∧
    run t x 4 = 2 * rem3 t x - (t+4) ∧
    run t x 4 = 16*x - 3*t - 10 ∧
    ¬ WindowState K (t+1) (run t x 1) ∧
    ¬ WindowState K (t+2) (run t x 2) ∧
    ¬ WindowState K (t+3) (run t x 3) ∧
    WindowState K (t+4) (run t x 4) := by
  rcases h with ⟨hW, hge, hW4⟩
  have h3 : run t x 3 = rem3 t x := three_step_window hW
  have hr4 : run t x 4 = (2 * rem3 t x) % (t+4) := run_four_eq hW
  have hrlt := rem3_lt_succ hW
  have hmod : (2 * rem3 t x) % (t+4) = 2 * rem3 t x - (t+4) := by
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  have h4 : run t x 4 = 2 * rem3 t x - (t+4) := by rw [hr4, hmod]
  have hfirst := first_two_out hW
  have hout3 : ¬ WindowState K (t+3) (run t x 3) := by
    intro hw
    have hupper := hw.2.2.2.1
    rw [h3] at hupper
    omega
  refine ⟨h3, h4, ?_, hfirst.1, hfirst.2, hout3, ?_⟩
  · have hl := hW.2.2.2.2
    rw [h4]
    unfold rem3
    omega
  · rwa [h4]

/-- A first return exactly at the fourth step. -/
def FirstReturn4 (K t x : Nat) : Prop :=
  WindowState K t x ∧
  ¬ WindowState K (t+1) (run t x 1) ∧
  ¬ WindowState K (t+2) (run t x 2) ∧
  ¬ WindowState K (t+3) (run t x 3) ∧
  WindowState K (t+4) (run t x 4)

/-- **Completeness of the two branches.**  Every four-step first return is
exactly branch `0010` or branch `0011`; the case split is on `2r<t+4`. -/
theorem firstReturn4_iff_branches {K t x : Nat} :
    FirstReturn4 K t x ↔ BranchA K t x ∨ BranchB K t x := by
  constructor
  · rintro ⟨hW, h1, h2, h3, h4⟩
    have hr4 : run t x 4 = (2 * rem3 t x) % (t+4) := run_four_eq hW
    by_cases hlt : 2 * rem3 t x < t+4
    · left
      refine ⟨hW, hlt, ?_⟩
      have hm : (2 * rem3 t x) % (t+4) = 2 * rem3 t x := Nat.mod_eq_of_lt hlt
      rw [← hm, ← hr4]
      exact h4
    · right
      have hge : t+4 ≤ 2 * rem3 t x := by omega
      have hrlt := rem3_lt_succ hW
      have hm : (2 * rem3 t x) % (t+4) = 2 * rem3 t x - (t+4) := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      refine ⟨hW, hge, ?_⟩
      rw [← hm, ← hr4]
      exact h4
  · intro hb
    rcases hb with ha | hb
    · have s := branchA_spec ha
      exact ⟨ha.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩
    · have s := branchB_spec hb
      exact ⟨hb.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2⟩

/-! ## General quotient word of length `p`

For a word `w = [q_1,...,q_p]` written from the first step to the last,
`Cw` and `Dw` are the integer coefficients
`C = sum_i 2^(p-i) q_i`, `D = sum_i i * 2^(p-i) q_i`, defined recursively
from the front (which matches the induction on the orbit). -/

def Cw : List Nat → Nat
  | [] => 0
  | q :: qs => q * 2 ^ qs.length + Cw qs

def Dw : List Nat → Nat
  | [] => 0
  | q :: qs => q * 2 ^ qs.length + Dw qs + Cw qs

/-- One abstract quotient step: subtract `q` copies of the new modulus. -/
def wnext (t x q : Nat) : Nat := 2*x - q*(t+1)

/-- Residue after following the quotient list `w` from `(t,x)`. -/
def wfollow (t x : Nat) : List Nat → Nat
  | [] => x
  | q :: qs => wfollow (t+1) (wnext t x q) qs

/-- At each step the subtraction is legal in `Nat`. -/
def WValid (t x : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => q*(t+1) ≤ 2*x ∧ WValid (t+1) (wnext t x q) qs

/-- **Affine formula for an arbitrary fixed quotient word** (additive form,
avoiding negative natural subtraction):
`x' + C*t + D = 2^p * x`. -/
theorem wfollow_affine (w : List Nat) :
    ∀ t x : Nat, WValid t x w →
      wfollow t x w + Cw w * t + Dw w = 2 ^ w.length * x := by
  induction w with
  | nil =>
    intro t x _
    simp [wfollow, Cw, Dw]
  | cons q qs ih =>
    intro t x hv
    rcases hv with ⟨hstep, hvalid⟩
    have hrec := ih (t+1) (wnext t x q) hvalid
    have hstep' : wnext t x q + q*(t+1) = 2*x := by
      unfold wnext
      omega
    have hpow : 2 ^ (q :: qs).length = 2 ^ qs.length * 2 := by
      simp [Nat.pow_succ]
    rw [hpow]
    simp only [wfollow, Cw, Dw]
    -- algebra over Nat with the induction equation and `hstep'`
    grind

/-- The exact same affine formula in `Int`, convenient for signs. -/
theorem wfollow_affine_int (w : List Nat) {t x : Nat} (hv : WValid t x w) :
    (wfollow t x w : Int) + (Cw w : Int) * (t : Int) + (Dw w : Int) =
      ((2 ^ w.length : Nat) : Int) * (x : Int) := by
  have h := wfollow_affine w t x hv
  exact_mod_cast h

/-- `h = 2^p - 1`. -/
def hval (p : Nat) : Nat := 2 ^ p - 1

/-- The periodic-word error quantity
`e_w = h^2 x - h C t - h D - p C`, evaluated in `Int`. -/
def ew (w : List Nat) (t x : Nat) : Int :=
  let p := w.length
  let h : Int := (hval p : Int)
  let C : Int := (Cw w : Int)
  let D : Int := (Dw w : Int)
  h^2 * (x : Int) - h * C * (t : Int) - h * D - (p : Int) * C

/-- `h = 2^p - 1` is positive for `p ≥ 1`. -/
theorem hval_pos {p : Nat} (hp : 1 ≤ p) : 0 < hval p := by
  unfold hval
  have : 2 ≤ 2 ^ p := by
    calc 2 = 2^1 := by decide
      _ ≤ 2^p := Nat.pow_le_pow_right (by omega) hp
  omega

/-- **One-period scaling.**  If the same word `w` is applied again to the
resulting state (which is shifted by `p = w.length` layers), then
`e_w' = 2^p * e_w`. -/
theorem ew_scale (w : List Nat) {t x : Nat} (hv : WValid t x w) :
    ew w (t + w.length) (wfollow t x w) =
      ((2 ^ w.length : Nat) : Int) * ew w t x := by
  have hZ := wfollow_affine_int w hv
  have hh : (hval w.length : Int) + 1 = ((2 ^ w.length : Nat) : Int) := by
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    unfold hval
    omega
  unfold ew
  grind

/-- The algebra behind the periodic exclusion: `e_w = 0` forces the integer
relation `p*C = h*k` for some integer `k` (equivalently `h ∣ p*C`). -/
theorem ew_zero_dvd (w : List Nat) {t x : Nat}
    (he : ew w t x = 0) :
    ∃ k : Int, (w.length : Int) * (Cw w : Int) = (hval w.length : Int) * k := by
  unfold ew at he
  -- divide the relation by h: the first three terms are multiples of h
  let h : Int := (hval w.length : Int)
  let C : Int := (Cw w : Int)
  let D : Int := (Dw w : Int)
  let p : Int := (w.length : Int)
  let xx : Int := (x : Int)
  let tt : Int := (t : Int)
  have hform : h^2 * xx - h * C * tt - h * D - p * C = 0 := he
  have hfac : h * (h * xx - C * tt - D) = p * C := by
    grind
  exact ⟨h * xx - C * tt - D, by grind⟩

/-- The two four-step branch words have coefficients
`(C,D)=(2,6)` and `(3,10)`, reproducing `16x-2t-6` and `16x-3t-10`. -/
theorem branch_word_coefficients :
    Cw [0,0,1,0] = 2 ∧ Dw [0,0,1,0] = 6 ∧
    Cw [0,0,1,1] = 3 ∧ Dw [0,0,1,1] = 10 := by
  decide

end RumorH1.Four
