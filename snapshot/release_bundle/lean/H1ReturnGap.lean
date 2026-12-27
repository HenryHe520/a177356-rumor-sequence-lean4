import H1UnitChain

/-! A177356 H1, round 24. Dyadic separation of unit return intervals. -/
namespace RumorH1.ReturnGap
open RumorH1 RumorH1.Four RumorH1.Dyadic RumorH1.SmallHit RumorH1.ExitSieve
  RumorH1.UnitChain

theorem weight_sandwich (w : List Nat) :
    Cw w ≤ Dw w ∧ Dw w ≤ w.length * Cw w := by
  induction w with
  | nil => simp [Cw,Dw]
  | cons b u ih =>
    simp only [Cw,Dw,List.length_cons]
    constructor
    · omega
    · rw [Nat.succ_mul, Nat.mul_add u.length]
      omega

/-- An exact return provides a positive numerator on any finer dyadic grid. -/
theorem grid {T h H : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hle : h ≤ H)
    (hr : run T 1 h = 1) :
    ∃ a : Nat, 0 < a ∧ (T+1)*a < 2^H ∧ 2^H ≤ (T+h+1)*a := by
  let w := RumorH1.Bits.bits T 1 h
  have hw : w.length = h := bits_length T 1 h
  have ha : 1 + Cw w * T + Dw w = 2^h := by
    have ha := RumorH1.Bits.run_affine T 1 h ht
    rw [hr,Nat.mul_one] at ha
    exact ha
  obtain ⟨hl,hu⟩ := weight_sandwich w
  rw [hw] at hu
  have hp : 0 < Cw w := by
    have hp2 : 2^1 ≤ (2:Nat)^h := Nat.pow_le_pow_right (by decide) hh
    by_cases he : Cw w = 0
    · rw [he, Nat.zero_mul] at ha
      rw [he,Nat.mul_zero] at hu
      omega
    · omega
  have lo : (T+1)*Cw w < 2^h := by
    rw [Nat.succ_mul, Nat.mul_comm T]
    omega
  have up : 2^h ≤ (T+h+1)*Cw w := by
    rw [Nat.succ_mul, Nat.add_mul, Nat.mul_comm T]
    omega
  let f := 2^(H-h)
  have hf : 0 < f := Nat.pow_pos (by decide)
  have eq : 2^H = 2^h*f := by
    unfold f
    rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  refine ⟨Cw w*f, Nat.mul_pos hp hf, ?_, ?_⟩
  · rw [eq, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right lo hf
  · rw [eq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right f up

theorem gap_size {T h : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h)
    (hr : run T 1 h = 1) : T+h+1 ≤ 2^h := by
  have hb := RumorH1.Bits.run_affine T 1 (h-1) ht
  rw [Nat.mul_one] at hb
  have hv : run T 1 (h-1) ≤ 2^(h-1) := by omega
  have he : 2 * run T 1 (h-1) % (T+h) = 1 := by
    rw [show T+h = T+(h-1)+1 by omega]
    change run T 1 (h-1+1) = 1
    rwa [Nat.sub_add_cancel hh]
  have hn : ¬ 2 * run T 1 (h-1) < T+h := by
    intro ha
    rw [Nat.mod_eq_of_lt ha] at he
    omega
  have hneq : 2 * run T 1 (h-1) ≠ T+h := by
    intro heq
    rw [heq,Nat.mod_self] at he
    omega
  have hp : (2:Nat)^h = 2^(h-1)*2 := by
    rw [← Nat.pow_succ, show (h-1).succ = h by omega]
  omega

/-- Two disjoint return intervals, with an optional gap between them. -/
theorem separated {T U h k H : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hu : T+h ≤ U) (hhH : h ≤ H) (hkH : k ≤ H)
    (hr : run T 1 h = 1) (hs : run U 1 k = 1) :
    (T+1)*(U+1) < (U+k-T)*2^H := by
  obtain ⟨a,_,ha,ha'⟩ := grid ht hh hhH hr
  obtain ⟨b,_,hb,hb'⟩ := grid (by omega) hk hkH hs
  have hab : b+1 ≤ a := by
    apply Nat.lt_of_not_ge
    intro hba
    have he := Nat.mul_le_mul (show T+h+1 ≤ U+1 by omega) hba
    omega
  have he := Nat.mul_le_mul_left (T+1) hab
  rw [Nat.mul_succ] at he
  have hsum : (U+k+1)*b = (T+1)*b+(U+k-T)*b := by
    rw [← Nat.add_mul,show T+1+(U+k-T) = U+k+1 by omega]
  have hl : T+1 ≤ (U+k-T)*b := by omega
  have hi := Nat.mul_le_mul_right (U+1) hl
  rw [Nat.mul_assoc, Nat.mul_comm b] at hi
  exact Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_left hb (by omega))

theorem consecutive {T h k : Nat} (ht : 1 ≤ T) (hh : 1 ≤ h) (hk : 1 ≤ k)
    (hr : run T 1 h = 1) (hs : run (T+h) 1 k = 1) :
    (T+1)*(T+h+1) < (h+k)*2^(max h k) := by
  have he := separated ht hh hk (Nat.le_refl _) (Nat.le_max_left h k)
    (Nat.le_max_right h k) hr hs
  rwa [show T+h+k-T = h+k by omega] at he

theorem chain_bound {s : Nat → Nat} (hc : Chain s) (i : Nat) :
    (s i+1)*(s (i+1)+1) < (s (i+2)-s i) *
      2^(max (s (i+1)-s i) (s (i+2)-s (i+1))) := by
  have ht := (chain_run hc i).2.1.1
  obtain ⟨hu,_,hv,hr⟩ := link_spec ht (hc.2 i)
  obtain ⟨hw,_,_,hs⟩ := link_spec hv.1 (hc.2 (i+1))
  change s (i+1)+4 ≤ s (i+2) at hw
  change run (s (i+1)) 1 (s (i+2)-s (i+1)) = 1 at hs
  have he := separated (by omega : 1 ≤ s i) (by omega) (by omega)
    (by omega) (Nat.le_max_left _ (s (i+2)-s (i+1)))
    (Nat.le_max_right _ _) hr hs
  rwa [show s (i+1)+(s (i+2)-s (i+1)) = s (i+2) by omega] at he

end RumorH1.ReturnGap
