import H1Return

/-!
A177356 H1. Remove all consecutive three-step returns from the
remaining termination obligation. Only the local rank decreases.
-/
namespace RumorH1.Block
open RumorH1.Window RumorH1.Return

def gap (t x : Nat) : Nat :=
  (49*x - (7*t+24)) + (7*t+24 - 49*x)

def rank (t x : Nat) : Nat :=
  7*t+24 - gap t x + (if gap t x = 3 then 1 else 0)

theorem gap_min (t x : Nat) : 3 ≤ gap t x := by
  unfold gap
  omega

theorem gap_max {K t x : Nat} (h : WindowState K t x) :
    gap t x ≤ 7*t+24 := by
  have hu := h.2.2.2.1
  unfold gap
  omega

theorem gap_eight {K t x : Nat} (h : WindowState K t x) :
    gap (t+3) (run t x 3) = 8 * gap t x := by
  rw [three_step_window h]
  have hl := h.2.2.2.2
  unfold gap
  omega

theorem first_two_out {K t x : Nat} (h : WindowState K t x) :
    ¬ WindowState K (t+1) (run t x 1) ∧
    ¬ WindowState K (t+2) (run t x 2) := by
  have hu := h.2.2.2.1
  have hl := h.2.2.2.2
  have h1 : run t x 1 = 2*x := by
    change 2*x % (t+1) = 2*x
    exact Nat.mod_eq_of_lt (by omega)
  have h2 : run t x 2 = 4*x := by
    change 2 * run t x 1 % (t+2) = 4*x
    rw [h1, show 2*(2*x) = 4*x by omega, Nat.mod_eq_of_lt hu]
  rw [h1,h2]
  unfold WindowState
  omega

theorem rank_drop {K t x : Nat} (h : WindowState K t x)
    (g : WindowState K (t+3) (run t x 3)) :
    rank (t+3) (run t x 3) < rank t x := by
  have a := gap_min t x
  have b := gap_max h
  have c := gap_max g
  have d := gap_eight h
  unfold rank
  split <;> split <;> omega

def ExitGoal (K : Nat) : Prop :=
  ∀ t x, WindowState K t x → ¬ WindowState K (t+3) (run t x 3) → Dies t x

theorem h1_iff_exit (K : Nat) :
    (∀ t x, 0 < x → x ≤ t → Dies t x) ↔ ExitGoal K := by
  constructor
  · exact fun H t x h _ => H t x h.2.1 h.2.2.1
  intro H
  apply (h1_iff_narrow K).mpr
  have aux : ∀ r t x, rank t x < r → WindowState K t x → Dies t x := by
    intro r
    induction r with
    | zero => intros; omega
    | succ r ih =>
      intro t x hr h
      by_cases g : WindowState K (t+3) (run t x 3)
      · have hd := rank_drop h g
        have dh := ih (t+3) (run t x 3) (by omega) g
        apply Classical.byContradiction
        intro hn
        have b : Bad t x := ⟨h.2.1, h.2.2.1, hn⟩
        have b3 : Bad (t+3) (run t x 3) := forward (forward (forward b))
        exact b3.2.2 dh
      · exact H t x h g
  exact fun t x hk hp ht hl hu =>
    aux (rank t x + 1) t x (by omega) ⟨hk,hp,ht,hl,hu⟩

end RumorH1.Block
