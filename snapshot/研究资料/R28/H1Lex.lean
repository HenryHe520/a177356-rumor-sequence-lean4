import H1Observe

/- Finite weighted expansions and their order, with trailing zeros identified. -/
namespace RumorH1.Lex
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.FirstHit
  RumorH1.ExitSieve RumorH1.Observe

def Exact (t x : Nat) (w : List Nat) : Prop :=
  Binary w ∧ 2^w.length * x = t * Cw w + Dw w

def HasWord (t x : Nat) : Prop := ∃ w, Exact t x w

/-- The first unequal bit changes from 0 to 1. A suffix of zeros is immaterial. -/
inductive Improves : List Nat → List Nat → Prop
  | first {u v} : Improves (0 :: u) (1 :: v)
  | keep {u v} (b : Nat) : Improves u v → Improves (b :: u) (b :: v)

def Best (t x : Nat) (w : List Nat) : Prop :=
  Exact t x w ∧ ∀ v, Exact t x v → ¬ Improves w v

def HasBest (t x : Nat) : Prop := ∃ w, Best t x w

theorem exact_nil {t x : Nat} : Exact t x [] ↔ x = 0 := by
  simp [Exact, Binary, Cw, Dw]

theorem exact_cons {t x b : Nat} {w : List Nat} :
    Exact t x (b :: w) ↔ (b = 0 ∨ b = 1) ∧ b*(t+1) ≤ 2*x ∧
      Exact (t+1) (wnext t x b) w := by
  have h : 2^(b::w).length * x = t*Cw (b::w) + Dw (b::w) ↔
      2^w.length * (2*x) = 2^w.length * (b*(t+1)) + ((t+1)*Cw w + Dw w) := by
    simp only [List.length_cons, Nat.pow_succ, Cw, Dw, Nat.mul_assoc]
    have e : t*(b*2^w.length+Cw w)+(b*2^w.length+Dw w+Cw w) =
        2^w.length*(b*(t+1))+((t+1)*Cw w+Dw w) := by grind
    rw [e]
  have hb : Binary (b :: w) ↔ (b = 0 ∨ b = 1) ∧ Binary w := by
    simp [Binary]
  unfold Exact
  rw [hb, h]
  constructor
  · rintro ⟨⟨hbit, hw⟩, he⟩
    have hl : b*(t+1) ≤ 2*x := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^w.length)
      omega
    refine ⟨hbit, hl, hw, ?_⟩
    rw [wnext, Nat.mul_sub, he]
    omega
  · rintro ⟨hbit, hl, hw, he⟩
    refine ⟨⟨hbit, hw⟩, ?_⟩
    have hsum : 2*x = b*(t+1) + wnext t x b := by unfold wnext; omega
    rw [hsum, Nat.mul_add, he]

theorem exact_bound {t x : Nat} {w : List Nat} (h : Exact t x w) : x ≤ t+1 := by
  have hc := Cw_lt_pow w h.1
  have hd := dw_bound h.1
  have ht := Nat.mul_le_mul_left t (show Cw w ≤ 2^w.length by omega)
  have he := h.2
  have hx : 2^w.length * x < 2^w.length * (t+2) := by
    rw [Nat.mul_add, Nat.mul_comm _ t, Nat.mul_comm _ 2]
    omega
  have := Nat.lt_of_mul_lt_mul_left hx
  omega

/-- Skipping a legal greedy 1 in an exact word lands the real orbit in {0,1}. -/
theorem skip_legal {t x : Nat} {w : List Nat} (h : Exact t x (0::w))
    (hl : t+1 ≤ 2*x) : 2*x % (t+1) ≤ 1 := by
  have hb := exact_bound (exact_cons.mp h).2.2
  simp [wnext] at hb
  rw [Nat.mod_eq_sub_mod hl]
  exact Nat.le_trans (Nat.mod_le _ _) (by omega)

private theorem next_le (t x : Nat) : 2*x % (t+1) ≤ t+1 :=
  Nat.le_of_lt (Nat.mod_lt _ (by omega))

theorem greedy_cons {t x : Nat} {v : List Nat} (hx : x ≤ t)
    (hv : Exact (t+1) (2*x % (t+1)) v) : Exact t x (bit t x :: v) := by
  obtain ⟨ha,hb⟩ := step t x hx
  apply exact_cons.mpr
  refine ⟨by unfold bit; split <;> simp, ha, ?_⟩
  rwa [hb]

theorem prepend {t x k : Nat} {v : List Nat} (hx : x ≤ t)
    (hv : Exact (t+k) (run t x k) v) : Exact t x (bits t x k ++ v) := by
  induction k generalizing t x with
  | zero => exact hv
  | succ k ih =>
    rw [restart, show t+(k+1) = t+1+k by omega] at hv
    rw [bits, List.cons_append]
    exact greedy_cons hx (ih (next_le t x) hv)

theorem greedy_best {t x k : Nat} (hx : x ≤ t) (hz : run t x k = 0) :
    Best t x (bits t x k) := by
  induction k generalizing t x with
  | zero =>
    refine ⟨exact_nil.mpr hz, ?_⟩
    intro v _ hi
    cases hi
  | succ k ih =>
    rw [restart] at hz
    have h := ih (next_le t x) hz
    rw [bits]
    refine ⟨greedy_cons hx h.1, ?_⟩
    intro v hv hi
    cases v with
    | nil => generalize bit t x = a at hi; cases hi
    | cons b v =>
      obtain ⟨hb,hl,ht⟩ := exact_cons.mp hv
      by_cases he : b = bit t x
      · subst b
        rw [(step t x hx).2] at ht
        have hh := h.2 v ht
        generalize bit t x = a at hi
        cases hi with
        | keep _ hf => exact hh hf
      · unfold bit at he hi
        split at he
        · have : b = 1 := by omega
          subst b
          simp at hl
          omega
        · rename_i hc
          simp only [if_neg hc] at hi
          have : b = 0 := by omega
          subst b
          cases hi

/-- A finite expansion supplied far enough down a live orbit strictly improves w. -/
theorem improve {t x k : Nat} {w v : List Nat} (hx : x ≤ t)
    (hw : Exact t x w) (hk : w.length ≤ k) (hn : run t x w.length ≠ 0)
    (hv : Exact (t+k) (run t x k) v) :
    Improves w (bits t x k ++ v) := by
  induction w generalizing t x k with
  | nil => exact False.elim (hn (exact_nil.mp hw))
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hk
      rw [List.length_cons, restart] at hn
      rw [restart, show t+(k+1) = t+1+k by omega] at hv
      rw [bits, List.cons_append]
      obtain ⟨hb,hl,ht⟩ := exact_cons.mp hw
      by_cases he : b = bit t x
      · subst b
        rw [(step t x hx).2] at ht
        exact Improves.keep _ (ih (next_le t x) ht hk hn hv)
      · unfold bit at he ⊢
        split at he
        · have : b = 1 := by omega
          subst b
          simp at hl
          omega
        · rename_i hc
          simp only [if_neg hc]
          have : b = 0 := by omega
          subst b
          exact Improves.first

theorem best_terminates {t x k : Nat} {w : List Nat} (hx : x ≤ t)
    (hw : Best t x w) (hk : w.length ≤ k) (hf : HasWord (t+k) (run t x k)) :
    run t x w.length = 0 := by
  obtain ⟨v,hv⟩ := hf
  apply Classical.byContradiction
  intro hn
  exact hw.2 _ (prepend hx hv) (improve hx hw.1 hk hn hv)

end RumorH1.Lex
