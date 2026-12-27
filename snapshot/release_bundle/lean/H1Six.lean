import H1ReturnTriple

/-! Round 24. An explicit logarithmic bound for six successive unit returns. -/
namespace RumorH1.Six
open RumorH1 RumorH1.Dyadic RumorH1.UnitChain RumorH1.ReturnGap
  RumorH1.ReturnTriple

def Visits (A : Nat → Nat) : Prop :=
  ∀ i, i < 6 → A i < A (i+1) ∧ run (A i) 1 (A (i+1)-A i) = 1

theorem six_in_window {A : Nat → Nat} {d H m q : Nat}
    (hv : Visits A) (w : Window (A 0) (6*H) d H m q) (hm : 2^m ≤ A 0) :
    ∃ i, i < 6 ∧ H < A (i+1)-A i := by
  apply Classical.byContradiction
  intro hn
  let g := fun i => A (i+1)-A i
  have hbound : ∀ i, i < 6 → g i ≤ H :=
    fun i hi => Nat.le_of_not_gt (fun hg => hn ⟨i,hi,hg⟩)
  have hmono : ∀ i j, i ≤ j → j ≤ 6 → A i ≤ A j := by
    intro i j ij hj
    induction j with
    | zero => have he : i = 0 := by omega
              exact he ▸ Nat.le_refl _
    | succ j ih =>
      by_cases h : i = j+1
      · exact h ▸ Nat.le_refl _
      · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (hv j (by omega)).1)
  have hup : ∀ i, i ≤ 6 → A i ≤ A 0+i*H := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      have h := hbound i (by omega)
      unfold g at h
      have := ih (by omega)
      rw [Nat.succ_mul]
      omega
  have hspace : ∀ i, i < 6 → m ≤ g i := by
    intro i hi
    obtain ⟨hle,hr⟩ := hv i hi
    have hlow := hmono 0 i (by omega) (by omega)
    have hn' := w.positive
    have hsize := gap_size (by omega) (by omega) hr
    apply Nat.le_of_not_gt
    intro hlt
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt hlt)
    unfold g at hpow
    omega
  apply no_six w A g
  · intro i hi
    obtain ⟨hle,hr⟩ := hv i hi
    have hu := Nat.le_trans (hmono (i+1) 6 (by omega) (by omega)) (hup 6 (by omega))
    exact ⟨hmono 0 i (by omega) (by omega), by unfold g; omega,
      by unfold g; omega, hbound i hi, hr⟩
  · intro i j hij hj
    have h := hspace i (by omega)
    have ho := hmono (i+1) j (by omega) (by omega)
    have hl := (hv i (by omega)).1
    unfold g at *
    omega

theorem explicit_window {N m a : Nat}
    (hn : 2^m ≤ N) (hn' : N < 2^(m+1)) (hm : 4096 ≤ m)
    (ha : 32*m ≤ 2^a) (hb : 2^a < 64*m) (hc : 2*a ≤ m) :
    Window N (6*(3*m-3*a)) (2*m-a) (3*m-3*a) m (2^(m-a-3)) := by
  let L := 6*(3*m-3*a)
  let d := 2*m-a
  let q := 2^(m-a-3)
  have hl : L+d ≤ 20*m := by unfold L d; omega
  have hpow : 2^a ≤ (2:Nat)^m := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < (2:Nat)^m := Nat.pow_pos (by decide)
  rw [Nat.pow_succ] at hn'
  have hN : N+L+d < 3*2^m := by omega
  have hd : (2:Nat)^d = 2^m * 2^(m-a) := by
    rw [← Nat.pow_add, show m+(m-a) = d by unfold d; omega]
  have hq : 2^(m-a) = 8*q := by
    unfold q
    rw [show 8 = (2:Nat)^3 by decide, ← Nat.pow_add,
      show 3+(m-a-3) = m-a by omega]
  have hqpos : 0 < q := Nat.pow_pos (by decide)
  have hsplit : (2:Nat)^a * 2^(m-a) = 2^m := by
    rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)]
  refine ⟨by omega,by omega,?_,?_,?_,?_⟩
  · change 2^d*(L+d) < N*N
    have he : (2:Nat)^d * 2^a = 2^m * 2^m := by
      rw [hd,Nat.mul_assoc,Nat.mul_comm (2^(m-a)),hsplit]
    have hle := Nat.mul_lt_mul_of_pos_left (show L+d < 2^a by omega)
      (Nat.pow_pos (by decide : 0 < 2) : 0 < (2:Nat)^d)
    rw [he] at hle
    exact Nat.lt_of_lt_of_le hle (Nat.mul_le_mul hn hn)
  · change (N+L+d)*(q+1) < 2^d
    have h := Nat.mul_lt_mul_of_pos_right hN (show 0 < q+1 by omega)
    have he : 3*2^m*(q+1) ≤ (2:Nat)^d := by
      rw [hd,Nat.mul_comm 3,Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.lt_of_lt_of_le h he
  · change 2*(N+L+d) < m*m*q
    have he : 6*2^m = (48*2^a)*q := by
      rw [← hsplit, hq]
      grind
    have hlt : 48*2^a ≤ m*m := by
      have h := Nat.mul_le_mul_right m hm
      omega
    have hle := Nat.mul_le_mul_right q hlt
    omega
  · change (L*L+2*L)*2^(3*m-3*a-d) ≤ N
    have hL : L*L+2*L ≤ (2:Nat)^(2*a) := by
      rw [show 2*a = a+a by omega,Nat.pow_add]
      have h1 : L+2 ≤ 2^a := by omega
      have h := Nat.mul_le_mul (show L ≤ 2^a by omega) h1
      rw [Nat.mul_add,Nat.mul_two] at h
      omega
    have h := Nat.mul_le_mul_right (2^(3*m-3*a-d)) hL
    rw [← Nat.pow_add,show 2*a+(3*m-3*a-d) = m by unfold d; omega] at h
    exact Nat.le_trans h hn

theorem six_log {A : Nat → Nat} {m a : Nat}
    (hv : Visits A) (hn : 2^m ≤ A 0) (hn' : A 0 < 2^(m+1)) (hm : 4096 ≤ m)
    (ha : 32*m ≤ 2^a) (hb : 2^a < 64*m) (hc : 2*a ≤ m) :
    ∃ i, i < 6 ∧ 3*m-3*a < A (i+1)-A i :=
  six_in_window hv (explicit_window hn hn' hm ha hb hc) hn

private theorem poly_pow {m : Nat} (hm : 32 ≤ m) : (64*m)*(64*m) ≤ 2^m := by
  induction m with
  | zero => omega
  | succ n step =>
    by_cases he : n+1 = 32
    · rw [he]; decide
    have hn : 32 ≤ n := by omega
    have ih := step hn
    rw [Nat.pow_succ]
    have h1 := Nat.mul_le_mul_right n hn
    have h2 : (64*(n+1))*(64*(n+1)) ≤ (64*n)*(64*n)*2 := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, ← Nat.mul_assoc]
      grind
    exact Nat.le_trans h2 (Nat.mul_le_mul_right _ ih)

def cutoff (T : Nat) : Nat := 3*T.log2 - 3*(64*T.log2-1).log2

theorem six_returns {A : Nat → Nat} (hv : Visits A) (hn : 2^4096 ≤ A 0) :
    ∃ i, i < 6 ∧ cutoff (A 0) < A (i+1)-A i := by
  let m := (A 0).log2
  let a := (64*m-1).log2
  have hp : A 0 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hn)
  have hm : 4096 ≤ m := (Nat.le_log2 hp).mpr hn
  have hb : 2^a < 64*m := by
    have h := Nat.log2_self_le (n := 64*m-1) (by omega)
    unfold a
    omega
  have ha : 32*m ≤ 2^a := by
    have h : 64*m-1 < 2^(a+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at h
    omega
  have hc : 2*a ≤ m := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [show 2*a = a+a by omega,Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hb) (Nat.le_of_lt hb))
      (poly_pow (by omega))
  exact six_log hv (Nat.log2_self_le hp) Nat.lt_log2_self hm ha hb hc

theorem chain_six {s : Nat → Nat} (hc : Chain s) {k : Nat} (hk : 2^4096 ≤ s k) :
    ∃ i, i < 6 ∧ cutoff (s k) < s (k+i+1)-s (k+i) := by
  have hv : Visits (fun i => s (k+i)) := by
    intro i _
    obtain ⟨hg,_,_,hr⟩ := link_spec (chain_run hc (k+i)).2.1.1 (hc.2 (k+i))
    exact ⟨by change s (k+i) < s (k+i+1); omega, hr⟩
  exact six_returns hv hk

end RumorH1.Six
