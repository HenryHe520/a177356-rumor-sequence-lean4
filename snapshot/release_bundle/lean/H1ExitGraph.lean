import H1InverseExit

/-!
# A177356 H1 — round 19: the graph of consecutive exits

This file records the missing-endpoint-bit counterexample, proves the
corrected consecutive-exit theorem, identifies edges with arithmetic
certificates, and bounds the gap of an edge by its endpoint layer.
-/
namespace RumorH1.ExitGraph
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.MatchBounds
  RumorH1.ExitRecurrence RumorH1.ExitTransition RumorH1.InverseExit

def witnessQ (n : Nat) : Nat := if 2 ≤ n then 1 else 0

theorem missing_hend_counterexample :
    Realizes 10 3 3 witnessQ 2 ∧
    QShape witnessQ 3 1 1 0 ∧
    witnessQ 3 ≠ bit (10 + 3) 3 ∧
    ExitAt (10 + 3) 3 0 ∧
    ¬ ExitAt 10 2 0 := by
  refine ⟨?hReal, ?hShape, ?hMissing, ?hEnd, ?hStart⟩
  · unfold Realizes
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro n hn
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  · unfold QShape
    refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
    · intro n hn
      have hn0 : n = 0 := by omega
      subst n
      decide
    · intro n hn
      have hn0 : n = 0 := by omega
      subst n
      decide
    · intro n hn
      omega
  · decide
  · unfold ExitAt
    refine ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
  · unfold ExitAt
    rintro ⟨_, _, r, hr, hne⟩
    have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact hne (by decide)
    · exact hne (by decide)
    · exact hne (by decide)

theorem old_statement_without_hend_false :
    ¬ (∀ (t D z x a m k : Nat) (q : Nat → Nat),
      Realizes t D z q x → QShape q D a m k →
      ExitAt (t + D) z 0 → Adj (ExitAt t x) 0 D) := by
  intro H
  have hc := missing_hend_counterexample
  have hAdj := H 10 3 3 2 1 1 0 witnessQ hc.1 hc.2.1 hc.2.2.2.1
  exact hc.2.2.2.2 hAdj.2.1

def Edge (t D z x : Nat) : Prop :=
  1 ≤ x ∧ x ≤ t ∧ run t x D = z ∧ Adj (ExitAt t x) 0 D

def Cert (t D z : Nat) : Prop :=
  ∃ (a m k : Nat) (q : Nat → Nat),
    QShape q D a m k ∧
    (∀ n, n < D → q n ≤ 1) ∧
    q D = bit (t+D) z ∧ q (D+1) = q D ∧
    2^D ∣ (z + weight t q D) ∧
    z + weight t q D < 2^(D-a-1) * (t+(a+1)+weight t q (a+1))

private abbrev fl (u x i : Nat) : Nat := ExitTransition.flip u x i

private theorem digit_binary_graph (u x i : Nat) :
    digit u x i = 0 ∨ digit u x i = 1 := by
  unfold digit bit
  by_cases h : 2 * run u x i < u + i + 1
  · simp [h]
  · simp [h]

private theorem digit_le_one_graph (u x i : Nat) : digit u x i ≤ 1 := by
  rcases digit_binary_graph u x i with h | h <;> omega

private theorem fl_binary_graph (u x i : Nat) :
    fl u x i = 0 ∨ fl u x i = 1 := by
  unfold fl ExitTransition.flip
  by_cases h : digit u x i = digit u x (i + 1)
  · simp [h]
  · simp [h]

private theorem fl_zero_iff_graph (u x i : Nat) :
    fl u x i = 0 ↔ digit u x i = digit u x (i + 1) := by
  unfold fl ExitTransition.flip
  by_cases h : digit u x i = digit u x (i + 1) <;> simp [h]

private theorem fl_one_iff_graph (u x i : Nat) :
    fl u x i = 1 ↔ digit u x i ≠ digit u x (i + 1) := by
  unfold fl ExitTransition.flip
  by_cases h : digit u x i = digit u x (i + 1) <;> simp [h]

private theorem digit_restart_graph (u x k n : Nat) :
    digit (u + k) (run u x k) n = digit u x (k + n) := by
  unfold digit
  have hidx : (u + k) + n = u + (k + n) := by omega
  rw [hidx, run_add u x k n]

private theorem exitAt_restart_graph (u x k n : Nat) :
    ExitAt (u + k) (run u x k) n ↔ ExitAt u x (k + n) := by
  unfold ExitAt
  have h1 : k + (n + 1) = k + n + 1 := by omega
  have h2 : k + (n + 2) = k + n + 2 := by omega
  constructor
  · rintro ⟨h01, h12, r, hr, hne⟩
    rw [digit_restart_graph u x k n, digit_restart_graph u x k (n + 1)] at h01
    rw [digit_restart_graph u x k (n + 1), digit_restart_graph u x k (n + 2)] at h12
    rw [digit_restart_graph u x k (n + r),
      digit_restart_graph u x k (n + 3 + r)] at hne
    have hr1 : k + (n + r) = k + n + r := by omega
    have hr2 : k + (n + 3 + r) = k + n + 3 + r := by omega
    rw [hr1, hr2] at hne
    exact ⟨by simpa [h1] using h01, by simpa [h1, h2] using h12, r, hr, hne⟩
  · rintro ⟨h01, h12, r, hr, hne⟩
    refine ⟨?_, ?_, r, hr, ?_⟩
    · rw [digit_restart_graph u x k n, digit_restart_graph u x k (n + 1)]
      simpa [h1] using h01
    · rw [digit_restart_graph u x k (n + 1), digit_restart_graph u x k (n + 2)]
      simpa [h1, h2] using h12
    · rw [digit_restart_graph u x k (n + r),
        digit_restart_graph u x k (n + 3 + r)]
      have hr1 : k + (n + r) = k + n + r := by omega
      have hr2 : k + (n + 3 + r) = k + n + 3 + r := by omega
      rw [hr1, hr2]
      exact hne

private theorem exitAt_local_iff {u x n : Nat} :
    ExitAt u x n ↔
      (fl u x n = 0 ∧ fl u x (n + 1) = 1) ∧
      ¬ (fl u x (n + 2) = 1 ∧ fl u x (n + 3) = 0 ∧ fl u x (n + 4) = 1) := by
  constructor
  · intro hE
    unfold ExitAt at hE
    rcases hE with ⟨h01, h12, r, hr, hne⟩
    have hf0 : fl u x n = 0 := (fl_zero_iff_graph u x n).mpr h01
    have hf1 : fl u x (n + 1) = 1 := (fl_one_iff_graph u x (n + 1)).mpr h12
    refine ⟨⟨hf0, hf1⟩, ?_⟩
    rintro ⟨hf2, hf3, hf4⟩
    have hd23ne_raw := (fl_one_iff_graph u x (n + 2)).mp hf2
    have hd23ne : digit u x (n + 2) ≠ digit u x (n + 3) := by
      simpa [show n + 2 + 1 = n + 3 by omega] using hd23ne_raw
    have hd34_raw := (fl_zero_iff_graph u x (n + 3)).mp hf3
    have hd34 : digit u x (n + 3) = digit u x (n + 4) := by
      simpa [show n + 3 + 1 = n + 4 by omega] using hd34_raw
    have hd45ne_raw := (fl_one_iff_graph u x (n + 4)).mp hf4
    have hd45ne : digit u x (n + 4) ≠ digit u x (n + 5) := by
      simpa [show n + 4 + 1 = n + 5 by omega] using hd45ne_raw
    have b0 := digit_le_one_graph u x n
    have b1 := digit_le_one_graph u x (n + 1)
    have b2 := digit_le_one_graph u x (n + 2)
    have b3 := digit_le_one_graph u x (n + 3)
    have b4 := digit_le_one_graph u x (n + 4)
    have b5 := digit_le_one_graph u x (n + 5)
    have heq0 : digit u x n = digit u x (n + 3) := by omega
    have heq1 : digit u x (n + 1) = digit u x (n + 4) := by omega
    have heq2 : digit u x (n + 2) = digit u x (n + 5) := by omega
    have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr3 with rfl | rfl | rfl
    · exact hne (by simpa using heq0)
    · exact hne (by simpa using heq1)
    · exact hne (by simpa using heq2)
  · rintro ⟨⟨hf0, hf1⟩, hnotpair⟩
    unfold ExitAt
    have hd01 : digit u x n = digit u x (n + 1) :=
      (fl_zero_iff_graph u x n).mp hf0
    have hd12raw := (fl_one_iff_graph u x (n + 1)).mp hf1
    have hd12 : digit u x (n + 1) ≠ digit u x (n + 2) := by
      simpa [show n + 1 + 1 = n + 2 by omega] using hd12raw
    refine ⟨hd01, hd12, ?_⟩
    rcases fl_binary_graph u x (n + 2) with h2zero | h2one
    · have hd23raw := (fl_zero_iff_graph u x (n + 2)).mp h2zero
      have hd23 : digit u x (n + 2) = digit u x (n + 3) := by
        simpa [show n + 2 + 1 = n + 3 by omega] using hd23raw
      have b0 := digit_le_one_graph u x n
      have b1 := digit_le_one_graph u x (n + 1)
      have b2 := digit_le_one_graph u x (n + 2)
      have b3 := digit_le_one_graph u x (n + 3)
      have hne : digit u x n ≠ digit u x (n + 3) := by omega
      exact ⟨0, by omega, by simpa using hne⟩
    · have hd23raw := (fl_one_iff_graph u x (n + 2)).mp h2one
      have hd23ne : digit u x (n + 2) ≠ digit u x (n + 3) := by
        simpa [show n + 2 + 1 = n + 3 by omega] using hd23raw
      rcases fl_binary_graph u x (n + 3) with h3zero | h3one
      · have h4notone : fl u x (n + 4) ≠ 1 := by
          intro h4one
          exact hnotpair ⟨h2one, h3zero, h4one⟩
        have h4zero : fl u x (n + 4) = 0 := by
          rcases fl_binary_graph u x (n + 4) with h4z | h4o
          · exact h4z
          · exact False.elim (h4notone h4o)
        have hd34raw := (fl_zero_iff_graph u x (n + 3)).mp h3zero
        have hd34 : digit u x (n + 3) = digit u x (n + 4) := by
          simpa [show n + 3 + 1 = n + 4 by omega] using hd34raw
        have hd45raw := (fl_zero_iff_graph u x (n + 4)).mp h4zero
        have hd45 : digit u x (n + 4) = digit u x (n + 5) := by
          simpa [show n + 4 + 1 = n + 5 by omega] using hd45raw
        have b2 := digit_le_one_graph u x (n + 2)
        have b3 := digit_le_one_graph u x (n + 3)
        have b4 := digit_le_one_graph u x (n + 4)
        have b5 := digit_le_one_graph u x (n + 5)
        have hne : digit u x (n + 2) ≠ digit u x (n + 5) := by omega
        exact ⟨2, by omega, by simpa using hne⟩
      · have hd34raw := (fl_one_iff_graph u x (n + 3)).mp h3one
        have hd34ne : digit u x (n + 3) ≠ digit u x (n + 4) := by
          simpa [show n + 3 + 1 = n + 4 by omega] using hd34raw
        have b0 := digit_le_one_graph u x n
        have b1 := digit_le_one_graph u x (n + 1)
        have b2 := digit_le_one_graph u x (n + 2)
        have b3 := digit_le_one_graph u x (n + 3)
        have b4 := digit_le_one_graph u x (n + 4)
        have hne : digit u x (n + 1) ≠ digit u x (n + 4) := by omega
        exact ⟨1, by omega, by simpa using hne⟩

theorem realizes_qshape_adjacent_exit {t D z x a m k : Nat} {q : Nat → Nat}
    (hreal : Realizes t D z q x) (hshape : QShape q D a m k)
    (hend : q D = bit (t + D) z)
    (hendpoint : ExitAt (t + D) z 0) :
    Adj (ExitAt t x) 0 D := by
  rcases hreal with ⟨hx1, hxt, hzrun, hqdig⟩
  rcases hshape with ⟨ha, hpair, hD, h0, hA, hM, hT⟩
  have hDpos : 0 < D := by omega
  have hqD_actual : q D = digit t x D := by
    rw [hend]
    unfold digit
    rw [hzrun]
  have hq_actual : ∀ n ≤ D, q n = digit t x n := by
    intro n hn
    by_cases hlt : n < D
    · exact (hqdig n hlt).symm
    · have hEq : n = D := by omega
      subst n
      exact hqD_actual
  have hflip_q : ∀ n < D, fl t x n = changeBit q n := by
    intro n hn
    have hqn : q n = digit t x n := hq_actual n (by omega)
    have hqn1 : q (n + 1) = digit t x (n + 1) := hq_actual (n + 1) (by omega)
    unfold fl ExitTransition.flip changeBit
    rw [hqn, hqn1]
  have h0' : fl t x 0 = 0 := by
    have hh := hflip_q 0 hDpos
    rw [hh]
    exact h0
  have hA' : ∀ n < a, fl t x (1 + n) = 1 := by
    intro n hn
    have hidx : 1 + n < D := by omega
    have hh := hflip_q (1 + n) hidx
    rw [hh]
    exact hA n hn
  have hM' : ∀ n < m, fl t x (1 + a + n) = 0 := by
    intro n hn
    have hidx : 1 + a + n < D := by omega
    have hh := hflip_q (1 + a + n) hidx
    rw [hh]
    exact hM n hn
  have hT' : ∀ n < k, fl t x (1 + a + m + 3*n) = 0 ∧
      fl t x (1 + a + m + 3*n + 1) = 1 ∧
      fl t x (1 + a + m + 3*n + 2) = 1 := by
    intro n hn
    have hidx0 : 1 + a + m + 3*n < D := by omega
    have hidx1 : 1 + a + m + 3*n + 1 < D := by omega
    have hidx2 : 1 + a + m + 3*n + 2 < D := by omega
    have hh0 := hflip_q (1 + a + m + 3*n) hidx0
    have hh1 := hflip_q (1 + a + m + 3*n + 1) hidx1
    have hh2 := hflip_q (1 + a + m + 3*n + 2) hidx2
    rw [hh0, hh1, hh2]
    have ht := hT n hn
    dsimp only at ht
    exact ht
  have hED : ExitAt t x D := by
    have h' : ExitAt (t + D) (run t x D) 0 := by rwa [hzrun]
    have h'' := (exitAt_restart_graph t x D 0).mp h'
    simpa using h''
  have hd_end : fl t x D = 0 ∧ fl t x (D + 1) = 1 := by
    have hE := hED
    unfold ExitAt at hE
    rcases hE with ⟨hEq, hNe, _⟩
    constructor
    · exact (fl_zero_iff_graph t x D).mpr hEq
    · have hraw := (fl_one_iff_graph t x (D + 1)).mpr hNe
      simpa [show D + 1 + 1 = D + 2 by omega] using hraw
  have hdr : fl t x (1 + a + m) = 0 ∧ fl t x (1 + a + m + 1) = 1 := by
    by_cases hk : 0 < k
    · have ht := hT' 0 hk
      constructor
      · simpa using ht.1
      · simpa using ht.2.1
    · have hk0 : k = 0 := by omega
      have hrD : 1 + a + m = D := by omega
      have hrD1 : 1 + a + m + 1 = D + 1 := by omega
      constructor
      · rw [hrD]
        exact hd_end.1
      · rw [hrD1]
        exact hd_end.2
  have hR0 : fl t x 0 = 0 ∧ fl t x 1 = 1 := by
    constructor
    · exact h0'
    · have hh := hA' 0 (by omega)
      simpa using hh
  have hE0 : ExitAt t x 0 := by
    apply (exitAt_local_iff (u := t) (x := x) (n := 0)).mpr
    refine ⟨hR0, ?_⟩
    rintro ⟨h2one, h3zero, h4one⟩
    have h2one' : fl t x 2 = 1 := by simpa using h2one
    have h3zero' : fl t x 3 = 0 := by simpa using h3zero
    have h4one' : fl t x 4 = 1 := by simpa using h4one
    by_cases ha1 : a = 1
    · have hd2zero : fl t x 2 = 0 := by
        by_cases hm : 0 < m
        · have hh := hM' 0 hm
          have hidx : 1 + a + 0 = 2 := by omega
          rwa [hidx] at hh
        · have hm0 : m = 0 := by omega
          by_cases hk : 0 < k
          · have hh := (hT' 0 hk).1
            have hidx : 1 + a + m + 3*0 = 2 := by omega
            rwa [hidx] at hh
          · have hk0 : k = 0 := by omega
            have hD2 : D = 2 := by omega
            have hh := hd_end.1
            rwa [hD2] at hh
      omega
    · by_cases ha2 : a = 2
      · have hmpos : 0 < m := by
          apply Nat.pos_of_ne_zero
          intro hm0
          exact hpair ⟨ha2, hm0⟩
        have hd4zero : fl t x 4 = 0 := by
          by_cases hm1 : 1 < m
          · have hh := hM' 1 hm1
            have hidx : 1 + a + 1 = 4 := by omega
            rwa [hidx] at hh
          · have hm1eq : m = 1 := by omega
            have hh := hdr.1
            have hidx : 1 + a + m = 4 := by omega
            rwa [hidx] at hh
        omega
      · have ha3 : 3 ≤ a := by omega
        have hd3one : fl t x 3 = 1 := by
          have hh := hA' 2 (by omega)
          have hidx : 1 + 2 = 3 := by omega
          rwa [hidx] at hh
        omega
  have hno : ∀ n, 0 < n → n < D → ¬ ExitAt t x n := by
    intro n hnpos hnD hEn
    have hloc := (exitAt_local_iff (u := t) (x := x) (n := n)).mp hEn
    have hRn := hloc.1
    by_cases hns : n < 1 + a
    · let u := n - 1
      have hult : u < a := by dsimp only [u]; omega
      have hidx : 1 + u = n := by dsimp only [u]; omega
      have hh := hA' u hult
      rw [hidx] at hh
      omega
    · have hsn : 1 + a ≤ n := by omega
      by_cases hnr : n < 1 + a + m
      · have hdn1zero : fl t x (n + 1) = 0 := by
          by_cases hnr1 : n + 1 < 1 + a + m
          · let u := n + 1 - (1 + a)
            have hu : u < m := by dsimp only [u]; omega
            have hidx : 1 + a + u = n + 1 := by dsimp only [u]; omega
            have hh := hM' u hu
            rwa [hidx] at hh
          · have hEq : n + 1 = 1 + a + m := by omega
            have hh := hdr.1
            rwa [hEq]
        omega
      · have hrn : 1 + a + m ≤ n := by omega
        let r := 1 + a + m
        let d := n - r
        let t0 := d / 3
        let v := d % 3
        have hdec : 3 * t0 + v = d := by
          dsimp only [t0, v]
          exact Nat.div_add_mod d 3
        have hvlt : v < 3 := by
          dsimp only [v]
          exact Nat.mod_lt d (by decide : 0 < 3)
        have hdlt : d < 3*k := by
          dsimp only [d, r]
          omega
        have htlt : t0 < k := by omega
        have hEqn : n = 1 + a + m + 3*t0 + v := by
          dsimp only [d, r] at hdec
          omega
        have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv3 with hv0 | hv1 | hv2
        · subst v
          have hEqn0 : n = 1 + a + m + 3*t0 := by omega
          have ht := hT' t0 htlt
          have hn2 : 1 + a + m + 3*t0 + 2 = n + 2 := by omega
          have hfl2 : fl t x (n + 2) = 1 := by
            rw [← hn2]
            exact ht.2.2
          have hRnext : fl t x (n + 3) = 0 ∧ fl t x (n + 4) = 1 := by
            by_cases hlast : t0 + 1 < k
            · have htn := hT' (t0 + 1) hlast
              have h1 : 1 + a + m + 3*(t0 + 1) = n + 3 := by omega
              have h2 : 1 + a + m + 3*(t0 + 1) + 1 = n + 4 := by omega
              constructor
              · simpa [h1] using htn.1
              · simpa [h2] using htn.2.1
            · have hlastEq : t0 + 1 = k := by omega
              have hD3 : n + 3 = D := by
                rw [hEqn0, hD, ← hlastEq]
                omega
              have hD4 : n + 4 = D + 1 := by omega
              constructor
              · rw [hD3]
                exact hd_end.1
              · rw [hD4]
                exact hd_end.2
          exact hloc.2 ⟨hfl2, hRnext.1, hRnext.2⟩
        · subst v
          have hnEq : n = 1 + a + m + 3*t0 + 1 := by omega
          have ht := hT' t0 htlt
          have hnEq' : 1 + a + m + 3*t0 + 1 = n := by omega
          have hfln : fl t x n = 1 := by
            rw [← hnEq']
            exact ht.2.1
          omega
        · subst v
          have hnEq : n = 1 + a + m + 3*t0 + 2 := by omega
          have ht := hT' t0 htlt
          have hnEq' : 1 + a + m + 3*t0 + 2 = n := by omega
          have hfln : fl t x n = 1 := by
            rw [← hnEq']
            exact ht.2.2
          omega
  refine ⟨hDpos, ?_, ?_, ?_⟩
  · exact hE0
  · exact hED
  · intro n hn0 hnD
    exact hno n hn0 hnD

theorem edge_iff_cert {t D z : Nat}
    (ht : 10 ≤ t) (hz : 1 ≤ z) (hlt : z < t + D)
    (he : ExitAt (t + D) z 0) :
    (∃ x, Edge t D z x) ↔ Cert t D z := by
  constructor
  · rintro ⟨x, hx1, hxt, hrun, hAdj⟩
    rcases adjacent_exit_shape (u := t) (x := x) (i := 0) (j := D) hAdj with
      ⟨a, m, k, hShape⟩
    let q : Nat → Nat := fun n => digit t x n
    have hQ : QShape q D a m k := by
      have hq := qshape_of_shape (u := t) (x := x) (i := 0) (j := D) hShape
      simpa [q] using hq
    have hb : ∀ n, n < D → q n ≤ 1 := by
      intro n _
      exact digit_le_one_graph t x n
    have hqD_actual : q D = digit t x D := rfl
    have hend : q D = bit (t + D) z := by
      rw [hqD_actual]
      unfold digit
      rw [hrun]
    have hqtail : q (D + 1) = q D := by
      have hED : ExitAt t x D := hAdj.2.2.1
      have hEq : digit t x D = digit t x (D + 1) := hED.1
      dsimp only [q]
      exact hEq.symm
    have hreal : Realizes t D z q x := by
      refine ⟨hx1, hxt, hrun, ?_⟩
      intro n _
      rfl
    have harith := (one_check_iff_of_shape (t := t) (D := D) (z := z)
      (a := a) (m := m) (k := k) (q := q) ht hz hlt hb hend hqtail hQ).mp
      ⟨x, hreal⟩
    exact ⟨a, m, k, q, hQ, hb, hend, hqtail, harith⟩
  · rintro ⟨a, m, k, q, hQ, hb, hend, htail, hdiv, hbound⟩
    have harith : 2^D ∣ (z + weight t q D) ∧
        z + weight t q D < 2^(D-a-1) * (t+(a+1)+weight t q (a+1)) :=
      ⟨hdiv, hbound⟩
    have hex := (one_check_iff_of_shape (t := t) (D := D) (z := z)
      (a := a) (m := m) (k := k) (q := q) ht hz hlt hb hend htail hQ).mpr harith
    rcases hex with ⟨x, hreal⟩
    have hAdj := realizes_qshape_adjacent_exit hreal hQ hend he
    exact ⟨x, hreal.1, hreal.2.1, hreal.2.2.1, hAdj⟩

theorem edge_gap_bound {t D z x h : Nat}
    (he : Edge t D z x) (hz : 1 ≤ z)
    (hh : 1 ≤ h) (hb : t + D ≤ 2^h) :
    D ≤ 3*h + 7 := by
  rcases he with ⟨hx1, hxt, hrun, hAdj⟩
  apply Classical.byContradiction
  intro hnot
  have hDgt : 3*h + 8 ≤ D := by omega
  have hbound : t + 1 + 3*h + 7 ≤ 2^h := by omega
  have hout := zero_or_exit_from (u := t) (x := x) (s := 1) (h := h)
    hx1 hxt hh hbound
  rcases hout with hzero | hexit
  · have hle : 1 + (2*h + 3) ≤ D := by omega
    have hzrun : run t x D = 0 := by
      apply zero_at_of_dies_of_le
      · exact hzero
      · exact hle
    omega
  · rcases hexit with ⟨i, hi, hiE⟩
    have hpos : 0 < 1 + i := by omega
    have hltD : 1 + i < D := by omega
    have hno := hAdj.2.2.2 (1 + i) hpos hltD
    exact hno hiE

end RumorH1.ExitGraph
