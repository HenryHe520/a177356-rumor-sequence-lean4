import H1MatchBounds

/-!
Round 13 completion of the small-residue development.
It contains the dyadic tail reduction, the small-residue dichotomy,
the one-scale and two-scale bounds, and the same-orbit overlap bounds.
-/
namespace RumorH1.SmallResidue
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.MatchBounds

/-- For a positive step count every reachable state is strictly below the
current absolute layer. -/
theorem run_lt_layer {t x k : Nat} (hk : 0 < k) : run t x k < t + k := by
  cases k with
  | zero => omega
  | succ k =>
    have hm := Nat.mod_lt (2 * run t x k) (show 0 < t + (k+1) by omega)
    exact hm


theorem bits_zero_of_zero (t r : Nat) : ∀ q ∈ bits t 0 r, q = 0 := by
  induction r generalizing t with
  | zero => simp [bits]
  | succ r ih =>
    intro q hq
    rw [bits] at hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · unfold bit; simp
    · apply ih (t+1)
      simpa using hmem

theorem dyadic_tail_J_01 {u x y a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L) :
    let p := 2^a
    let m := L - h0
    let Xa := run u x a
    let Ya := run (u + p) y a
    let K : Int := (y : Int) - (x : Int) - (Cw (bits u x a) : Int)
    let J : Int := ((2^m : Nat) : Int) * K - (Cw (bits (u + a) Xa m) : Int)
    a < h0 ∧
    (Ya : Int) - (Xa : Int) = (p : Int) * K ∧
    (run (u + p) y (a + m) : Int) - (run u x (a + m) : Int) = (p : Int) * J ∧
    (J = 0 ∨ J = 1) := by
  let p : Nat := 2^a
  let m : Nat := L - h0
  let Xa : Nat := run u x a
  let Ya : Nat := run (u + p) y a
  let K : Int := (y : Int) - (x : Int) - (Cw (bits u x a) : Int)
  let J : Int := ((2^m : Nat) : Int) * K - (Cw (bits (u + a) Xa m) : Int)
  have hp_pos : 0 < p := Nat.pow_pos (by decide : 0 < 2)
  have hyu' : y ≤ u + p := hyu
  have ha_lt_h0 : a < h0 := by
    apply Classical.byContradiction
    intro hnot
    have hle : h0 ≤ a := by omega
    have hpge : 2^h0 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    have hLpos : 0 < L := by omega
    have h2 : 2^a + 2 ≤ 2^h0 := by omega
    omega
  have ha_le_L : a ≤ L := by omega
  have hprefA : bits u x a = bits (u + p) y a :=
    bits_prefix_eq (t1 := u) (x1 := x) (t2 := u + p) (x2 := y)
      (k := a) (n := L) ha_le_L heq
  have hdelA := run_diff_affine (t := u) (p := p) (x := x) (y := y)
    (k := a) hxu hyu' hprefA
  have hDa : (Ya : Int) - (Xa : Int) = (p : Int) * K := by
    dsimp only [Xa, Ya, K, p] at hdelA ⊢
    grind
  have hXa_le : Xa ≤ u + a := by
    dsimp only [Xa]
    exact run_le_layer hxu a
  have hYa_le : Ya ≤ (u + a) + p := by
    dsimp only [Ya]
    have hb := run_le_layer hyu' a
    omega
  -- equality of the suffix beginning at time `a`
  have hsufA : bits (u + a) Xa (L - a) = (bits u x L).drop a := by
    have hs := bits_suffix u x a (L - a)
    rw [show a + (L - a) = L by omega] at hs
    simpa [Xa] using hs
  have hsufB : bits ((u + a) + p) Ya (L - a) =
      (bits (u + p) y L).drop a := by
    have hs := bits_suffix (u + p) y a (L - a)
    rw [show a + (L - a) = L by omega] at hs
    rw [show (u + p) + a = (u + a) + p by omega] at hs
    simpa [Ya] using hs
  have htail_eq : bits (u + a) Xa (L - a) =
      bits ((u + a) + p) Ya (L - a) := by
    rw [hsufA, hsufB, heq]
  -- the middle block of length `m = L - h0`
  have hm_le : m ≤ L - a := by
    dsimp only [m]
    omega
  have hmid_eq : bits (u + a) Xa m = bits ((u + a) + p) Ya m :=
    bits_prefix_eq (t1 := u + a) (x1 := Xa) (t2 := (u + a) + p) (x2 := Ya)
      (k := m) (n := L - a) hm_le htail_eq
  let Xm : Nat := run (u + a) Xa m
  let Ym : Nat := run ((u + a) + p) Ya m
  let Cmid : Nat := Cw (bits (u + a) Xa m)
  have hdelmid := run_diff_affine (t := u + a) (p := p) (x := Xa) (y := Ya)
    (k := m) hXa_le hYa_le hmid_eq
  have hDmid : (Ym : Int) - (Xm : Int) = (p : Int) * J := by
    dsimp only [Ym, Xm, Cmid, J] at hdelmid ⊢
    grind
  have hXam : run u x (a + m) = Xm := by
    dsimp only [Xm, Xa]
    exact run_add u x a m
  have hYam : run (u + p) y (a + m) = Ym := by
    have h := run_add (u + p) y a m
    dsimp only [Ym, Ya]
    rw [h]
    have hshift : (u + p) + a = (u + a) + p := by omega
    rw [hshift]
  have hDmidAm :
      (run (u + p) y (a + m) : Int) - (run u x (a + m) : Int) =
        (p : Int) * J := by
    rw [hXam, hYam]
    exact hDmid
  -- the last block of length `r = h0 - a`
  let r : Nat := h0 - a
  let Cr : Nat := Cw (bits ((u + a) + m) Xm r)
  have hsuffixR : bits ((u + a) + m) Xm r =
      bits (((u + a) + m) + p) Ym r := by
    have h1 := bits_suffix (u + a) Xa m r
    have h2 := bits_suffix ((u + a) + p) Ya m r
    have hmr : m + r = L - a := by
      dsimp only [m, r]
      omega
    have hlayer2 : ((u + a) + p) + m = ((u + a) + m) + p := by omega
    rw [hmr] at h1 h2
    rw [hlayer2] at h2
    rw [h1, h2]
    simpa [Xm, Ym] using congrArg (fun l => l.drop m) htail_eq
  have hxR : Xm ≤ (u + a) + m := by
    dsimp only [Xm]
    exact run_le_layer hXa_le m
  have hyR : Ym ≤ ((u + a) + m) + p := by
    dsimp only [Ym]
    have hb := run_le_layer hYa_le m
    omega
  have hdelR := run_diff_affine (t := (u + a) + m) (p := p)
    (x := Xm) (y := Ym) (k := r) hxR hyR hsuffixR
  have hamr : a + m + r = L := by
    dsimp only [m, r]
    omega
  have hXend : run ((u + a) + m) Xm r = run u x L := by
    have h2 := run_add u x (a + m) r
    rw [hamr, show u + (a + m) = (u + a) + m by omega, hXam] at h2
    exact h2.symm
  have hYend : run (((u + a) + m) + p) Ym r = run (u + p) y L := by
    have h2 := run_add (u + p) y (a + m) r
    rw [hamr, show (u + p) + (a + m) = ((u + a) + m) + p by omega, hYam] at h2
    exact h2.symm
  have hpowrel : p * 2^r = 2^h0 := by
    dsimp only [p, r]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hprInt : (p : Int) * ((2^r : Nat) : Int) = ((2^h0 : Nat) : Int) := by
    exact_mod_cast hpowrel
  have hCr_mem : ∀ q ∈ bits ((u + a) + m) Xm r, q = 0 ∨ q = 1 :=
    bits_mem hxR r
  have hCr_ltN : Cr < 2^r := by
    have hc := Cw_lt_pow (bits ((u + a) + m) Xm r) hCr_mem
    simpa [Cr, bits_len hxR r] using hc
  have hCr_lt : (Cr : Int) < ((2^r : Nat) : Int) := by
    exact_mod_cast hCr_ltN
  have hDfinal :
      (run (u + p) y L : Int) - (run u x L : Int) =
        (p : Int) * (((2^r : Nat) : Int) * J - (Cr : Int)) := by
    dsimp only [Cr] at hdelR ⊢
    rw [← hYend, ← hXend, hdelR, hDmid]
    grind
  have hXend_le : run u x L ≤ u + L := run_le_layer hxu L
  have hYend_le : run (u + p) y L ≤ u + p + L := run_le_layer hyu' L
  have hXend_lt : run u x L < 2^h0 := by omega
  have hboundp : u + p + L ≤ 2^h0 := hbound
  have hYend_lt : run (u + p) y L < 2^h0 :=
    Nat.lt_of_lt_of_le
      (run_lt_layer (t := u + p) (x := y) (show 0 < L by omega)) hboundp
  have hHpos : (0 : Int) < ((2^h0 : Nat) : Int) := by
    have hpow := Nat.pow_pos (a := 2) (n := h0) (by decide : 0 < 2)
    exact_mod_cast hpow
  have hlo : -((2^h0 : Nat) : Int) <
      (p : Int) * (((2^r : Nat) : Int) * J - (Cr : Int)) := by
    rw [← hDfinal]
    have hXltI : (run u x L : Int) < ((2^h0 : Nat) : Int) := by
      exact_mod_cast hXend_lt
    have hY0I : (0 : Int) ≤ (run (u + p) y L : Int) := by
      exact_mod_cast Nat.zero_le _
    omega
  have hhi : (p : Int) * (((2^r : Nat) : Int) * J - (Cr : Int)) <
      ((2^h0 : Nat) : Int) := by
    rw [← hDfinal]
    have hYltI : (run (u + p) y L : Int) < ((2^h0 : Nat) : Int) := by
      exact_mod_cast hYend_lt
    have hX0I : (0 : Int) ≤ (run u x L : Int) := by
      exact_mod_cast Nat.zero_le _
    omega
  have hj : J = 0 ∨ J = 1 :=
    mid_pair_int hp_pos hprInt hCr_lt hlo hhi
  dsimp only
  exact ⟨ha_lt_h0, hDa, hDmidAm, hj⟩

theorem dyadic_small_residue_dichotomy {u x y a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L) :
    let p := 2^a
    let m := L - h0
    let Xa := run u x a
    let Ya := run (u + p) y a
    let Xm := run (u + a) Xa m
    ((Ya : Int) - (Xa : Int) = 0 ∧
      (∀ q ∈ bits (u + a) Xa m, q = 0) ∧
      2^m * Xa = Xm ∧ Xm ≤ u + a + m - 1) ∨
    ((Ya : Int) - (Xa : Int) = (p : Int) ∧
      (∀ q ∈ bits (u + a) Xa m, q = 1) ∧
      1 ≤ Xm ∧ 2^m * (u + a + 2 - Xa) = u + a + m + 2 - Xm ∧
      2^m * (u + a + 2 - Xa) ≤ u + a + m + 1) := by
  let p : Nat := 2^a
  let m : Nat := L - h0
  let Xa : Nat := run u x a
  let Ya : Nat := run (u + p) y a
  let K : Int := (y : Int) - (x : Int) - (Cw (bits u x a) : Int)
  let Cmid : Nat := Cw (bits (u + a) Xa m)
  let J : Int := ((2^m : Nat) : Int) * K - (Cmid : Int)
  let Xm : Nat := run (u + a) Xa m
  have hmain := dyadic_tail_J_01 hu hxu hyu hhL hbound heq
  dsimp only at hmain
  rcases hmain with ⟨ha, hDaExp, hDmid, hJ⟩
  have hDa' : (Ya : Int) - (Xa : Int) = (p : Int) * K := hDaExp
  have hJ' : J = 0 ∨ J = 1 := hJ
  have hm_pos : 0 < m := by
    dsimp only [m]
    omega
  have hXa_le : Xa ≤ u + a := by
    dsimp only [Xa]
    exact run_le_layer hxu a
  have hXam : run u x (a + m) = Xm := by
    dsimp only [Xm, Xa]
    exact run_add u x a m
  have hDmidX :
      (run (u + p) y (a + m) : Int) - (Xm : Int) = (p : Int) * J := by
    have h := hDmid
    rw [hXam] at h
    exact h
  have hCmid_mem : ∀ q ∈ bits (u + a) Xa m, q = 0 ∨ q = 1 :=
    bits_mem hXa_le m
  have hCmid_ltN : Cmid < 2^m := by
    have hc := Cw_lt_pow (bits (u + a) Xa m) hCmid_mem
    simpa [Cmid, bits_len hXa_le m] using hc
  have hCmid_lt : (Cmid : Int) < ((2^m : Nat) : Int) := by
    exact_mod_cast hCmid_ltN
  have hPowPosN : 0 < 2^m := Nat.pow_pos (by decide : 0 < 2)
  have hPowPosI : (0 : Int) < ((2^m : Nat) : Int) := by
    exact_mod_cast hPowPosN
  rcases hJ' with hJ0 | hJ1
  · have hJK : ((2^m : Nat) : Int) * K = (Cmid : Int) := by
      dsimp only [J] at hJ0
      omega
    have hbnd := int_mul_eq_zero_bounds
      (B := ((2^m : Nat) : Int)) (K := K) (C := Cmid)
      hPowPosI hCmid_lt hJK
    have hK0 : K = 0 := hbnd.1
    have hC0Int : (Cmid : Int) = 0 := hbnd.2
    have hDa0 : (Ya : Int) - (Xa : Int) = 0 := by
      simpa [hK0] using hDa'
    have hC0 : Cmid = 0 := by
      exact_mod_cast hC0Int
    have hzeroBits : ∀ q ∈ bits (u + a) Xa m, q = 0 := by
      apply Cw_eq_zero (bits (u + a) Xa m) hCmid_mem
      dsimp only [Cmid] at hC0 ⊢
      exact hC0
    have hrunZ := run_of_bits_zero hXa_le m hzeroBits
    have hPowEq : 2^m * Xa = Xm := by
      dsimp only [Xm]
      exact hrunZ.symm
    have hXm_lt : Xm < u + a + m := by
      dsimp only [Xm]
      exact run_lt_layer (t := u + a) (x := Xa) (k := m) hm_pos
    have hUpper : Xm ≤ u + a + m - 1 := by omega
    dsimp only
    exact Or.inl ⟨hDa0, hzeroBits, hPowEq, hUpper⟩
  · have hJK1 : ((2^m : Nat) : Int) * K - (Cmid : Int) = 1 := by
      dsimp only [J] at hJ1
      omega
    have hbnd := int_mul_eq_one_bounds
      (B := ((2^m : Nat) : Int)) (K := K) (C := Cmid)
      hPowPosI hCmid_lt hJK1
    have hK1 : K = 1 := hbnd.1
    have hCmaxInt : (Cmid : Int) = ((2^m : Nat) : Int) - 1 := hbnd.2
    have hDa1 : (Ya : Int) - (Xa : Int) = (p : Int) := by
      simpa [hK1] using hDa'
    have hCmax : Cmid = 2^m - 1 := by omega
    have honeBits : ∀ q ∈ bits (u + a) Xa m, q = 1 := by
      apply Cw_eq_max (bits (u + a) Xa m) hCmid_mem
      dsimp only [Cmid] at hCmax ⊢
      simpa [bits_len hXa_le m] using hCmax
    have hmirror := mirror_of_bits_one hXa_le m honeBits
    have hMirror : 2^m * (u + a + 2 - Xa) = u + a + m + 2 - Xm := by
      dsimp only [Xm] at hmirror ⊢
      exact hmirror.symm
    have hposXm : 1 ≤ Xm := by
      apply Classical.byContradiction
      intro hnot
      have hXm0 : Xm = 0 := by omega
      have hYm0Int : ((run (u + p) y (a + m) : Nat) : Int) = (p : Int) := by
        have h := hDmidX
        rw [hXm0, hJ1] at h
        simpa using h
      have hYm0 : run (u + p) y (a + m) = p := by
        exact_mod_cast hYm0Int
      let r : Nat := h0 - a
      have hamr : a + m + r = L := by
        dsimp only [m, r]
        omega
      have hsufX : bits ((u + a) + m) Xm r = (bits u x L).drop (a + m) := by
        have hs := bits_suffix u x (a + m) r
        rw [hamr, show u + (a + m) = (u + a) + m by omega, hXam] at hs
        exact hs
      have hsufY : bits (((u + a) + m) + p) (run (u + p) y (a + m)) r =
          (bits (u + p) y L).drop (a + m) := by
        have hs := bits_suffix (u + p) y (a + m) r
        rw [hamr, show (u + p) + (a + m) = ((u + a) + m) + p by omega] at hs
        exact hs
      have hsuffixR : bits ((u + a) + m) Xm r =
          bits (((u + a) + m) + p) (run (u + p) y (a + m)) r := by
        rw [hsufX, hsufY, heq]
      have hXzero : ∀ q ∈ bits ((u + a) + m) Xm r, q = 0 := by
        intro q hq
        rw [hXm0] at hq
        exact bits_zero_of_zero ((u + a) + m) r q hq
      have hYzero :
          ∀ q ∈ bits (((u + a) + m) + p) (run (u + p) y (a + m)) r, q = 0 := by
        intro q hq
        rw [← hsuffixR] at hq
        exact hXzero q hq
      have hYzeroP : ∀ q ∈ bits (((u + a) + m) + p) p r, q = 0 := by
        simpa [hYm0] using hYzero
      have hrunY := run_of_bits_zero
        (t := ((u + a) + m) + p) (x := p)
        (Nat.le_add_left p ((u + a) + m)) r hYzeroP
      have hRunTail : run (u + p) y L = 2^r * p := by
        have hLsplit := run_add (u + p) y (a + m) r
        rw [hamr, show (u + p) + (a + m) = ((u + a) + m) + p by omega,
          hYm0] at hLsplit
        rw [hLsplit]
        exact hrunY
      have hpoweq : 2^r * p = 2^h0 := by
        dsimp only [p, r]
        rw [← Nat.pow_add]
        congr 1
        omega
      have hRunLt := run_lt_layer (t := u + p) (x := y)
        (show 0 < L by omega)
      have hRunLt2 : run (u + p) y L < 2^h0 := by
        have hle : u + p + L ≤ 2^h0 := hbound
        omega
      rw [hRunTail, hpoweq] at hRunLt2
      exact Nat.lt_irrefl _ hRunLt2
    have hupper : 2^m * (u + a + 2 - Xa) ≤ u + a + m + 1 := by
      rw [hMirror]
      omega
    dsimp only
    exact Or.inr ⟨hDa1, honeBits, hposXm, hMirror, hupper⟩

theorem dyadic_small_residue_min {u x y a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L) :
    2^(L - h0) * min (run u x a) (u + a + 2 - run u x a) ≤
      u + a + (L - h0) + 1 := by
  have hd := dyadic_small_residue_dichotomy hu hxu hyu hhL hbound heq
  dsimp only at hd
  rcases hd with h0branch | h1branch
  · rcases h0branch with ⟨_, _, hPow, hUpper⟩
    have hmin := Nat.mul_le_mul_left (2^(L - h0))
      (Nat.min_le_left (run u x a) (u + a + 2 - run u x a))
    have hle : 2^(L - h0) * run u x a ≤ u + a + (L - h0) + 1 := by
      rw [hPow]
      omega
    exact Nat.le_trans hmin hle
  · rcases h1branch with ⟨_, _, _, _, hUpper⟩
    have hmin := Nat.mul_le_mul_left (2^(L - h0))
      (Nat.min_le_right (run u x a) (u + a + 2 - run u x a))
    exact Nat.le_trans hmin hUpper

theorem dyadic_two_scale_upper {u x y a h0 L h1 : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u) (hyu : y ≤ u + 2^a)
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) y L)
    (hposX : 0 < run u x a) (hh1 : 1 ≤ h1)
    (hb1 : u + L ≤ 2^h1) :
    L < h0 + h1 := by
  apply Classical.byContradiction
  intro hnot
  have hle : h0 + h1 ≤ L := by omega
  have hm_ge : h1 ≤ L - h0 := by omega
  have hpowle : 2^h1 ≤ 2^(L - h0) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hm_ge
  have ha_lt_h0 : a < h0 := by
    apply Classical.byContradiction
    intro hnota
    have hle' : h0 ≤ a := by omega
    have hpge : 2^h0 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) hle'
    have hLpos : 0 < L := by omega
    have h2 : 2^a + 2 ≤ 2^h0 := by omega
    omega
  have ham_le : a + (L - h0) ≤ L - 1 := by omega
  have hXa_le : run u x a ≤ u + a := run_le_layer hxu a
  have hd := dyadic_small_residue_dichotomy hu hxu hyu hhL hbound heq
  dsimp only at hd
  rcases hd with h0branch | h1branch
  · rcases h0branch with ⟨_, _, hPow, hUpper⟩
    have hXa_pos : 1 ≤ run u x a := by omega
    have hmulRaw : 2^(L - h0) * 1 ≤ 2^(L - h0) * run u x a :=
      Nat.mul_le_mul_left (2^(L - h0)) hXa_pos
    have hmulXa : 2^(L - h0) ≤ 2^(L - h0) * run u x a := by
      simpa using hmulRaw
    have hlt : u + a + (L - h0) - 1 < 2^h1 := by omega
    omega
  · rcases h1branch with ⟨_, _, _, _, hUpper⟩
    have hBa_ge : 2 ≤ u + a + 2 - run u x a := by omega
    have hmul := Nat.mul_le_mul hpowle hBa_ge
    have hmul' : 2 * 2^h1 ≤
        2^(L - h0) * (u + a + 2 - run u x a) := by
      rw [Nat.mul_comm (2^h1) 2] at hmul
      exact hmul
    have hUpperNat : u + a + (L - h0) + 1 ≤ 2^h1 := by omega
    have hsmall : 2 * 2^h1 ≤ 2^h1 :=
      Nat.le_trans hmul' (Nat.le_trans hUpper hUpperNat)
    have hpowpos : 0 < 2^h1 := Nat.pow_pos (by decide : 0 < 2)
    omega

private theorem pos_at_a_of_pos_shift {u x a : Nat}
    (hpos : 0 < run u x (2^a)) : 0 < run u x a := by
  have hap : a ≤ 2^a := le_two_pow a
  apply Classical.byContradiction
  intro hnot
  have hzero : run u x a = 0 := by omega
  have hsplit : 2^a = a + (2^a - a) := by omega
  have hz : run u x (2^a) = 0 := by
    rw [hsplit, run_add, hzero, run_zero]
  omega

theorem same_orbit_dyadic_overlap {u x a h0 L : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u)
    (hposP : 0 < run u x (2^a))
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) (run u x (2^a)) L) :
    L < h0 + 2^a := by
  have hXa_le : run u x a ≤ u + a := run_le_layer hxu a
  have hyu : run u x (2^a) ≤ u + 2^a := run_le_layer hxu (2^a)
  have hposXa : 0 < run u x a := pos_at_a_of_pos_shift hposP
  have hRunXaP :
      run (u + a) (run u x a) (2^a) =
        run (u + 2^a) (run u x (2^a)) a := by
    rw [← run_add u x a (2^a)]
    rw [show a + 2^a = 2^a + a by omega]
    rw [run_add u x (2^a) a]
  have hp_pos : 0 < 2^a := Nat.pow_pos (by decide : 0 < 2)
  have hp2 : 2 ≤ 2^(2^a) := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 1 ≤ 2^a by omega)
    simpa using hpow
  apply Classical.byContradiction
  intro hnot
  have hle : h0 + 2^a ≤ L := by omega
  have hp_le_m : 2^a ≤ L - h0 := by omega
  have hd := dyadic_small_residue_dichotomy hu hxu hyu hhL hbound heq
  dsimp only at hd
  rcases hd with h0branch | h1branch
  · rcases h0branch with ⟨hDiff0, hBits0, _, _⟩
    have hYaXa : run (u + 2^a) (run u x (2^a)) a = run u x a := by
      have hI : ((run (u + 2^a) (run u x (2^a)) a : Nat) : Int) =
          ((run u x a : Nat) : Int) := by omega
      exact_mod_cast hI
    have hbitsP :
        ∀ q ∈ bits (u + a) (run u x a) (2^a), q = 0 := by
      intro q hq
      have htake := bits_take (u + a) (run u x a)
        (k := 2^a) (n := L - h0) hp_le_m
      rw [← htake] at hq
      exact hBits0 q (List.mem_of_mem_take hq)
    have hrunZ := run_of_bits_zero hXa_le (2^a) hbitsP
    have hXeq : 2^(2^a) * run u x a = run u x a := by
      rw [← hrunZ, hRunXaP, hYaXa]
    have hmul : 2 * run u x a ≤ 2^(2^a) * run u x a :=
      Nat.mul_le_mul_right (run u x a) hp2
    have hpos2 : run u x a < 2 * run u x a := by omega
    omega
  · rcases h1branch with ⟨hDiff1, hBits1, _, _, _⟩
    have hYaXap :
        run (u + 2^a) (run u x (2^a)) a = run u x a + 2^a := by
      have hDiff1' :
          ((run (u + 2^a) (run u x (2^a)) a : Nat) : Int) -
            ((run u x a : Nat) : Int) = ((2^a : Nat) : Int) := by
        simpa using hDiff1
      have hI : ((run (u + 2^a) (run u x (2^a)) a : Nat) : Int) =
          ((run u x a + 2^a : Nat) : Int) := by
        change ((run (u + 2^a) (run u x (2^a)) a : Nat) : Int) =
          (run u x a : Int) + (2^a : Int)
        exact (Int.sub_eq_iff_eq_add').mp hDiff1'
      exact_mod_cast hI
    have hbitsP :
        ∀ q ∈ bits (u + a) (run u x a) (2^a), q = 1 := by
      intro q hq
      have htake := bits_take (u + a) (run u x a)
        (k := 2^a) (n := L - h0) hp_le_m
      rw [← htake] at hq
      exact hBits1 q (List.mem_of_mem_take hq)
    have hm := mirror_of_bits_one hXa_le (2^a) hbitsP
    rw [hRunXaP, hYaXap] at hm
    have hB : (u + a) + 2^a + 2 - (run u x a + 2^a) =
        u + a + 2 - run u x a := by omega
    rw [hB] at hm
    have hBge : 2 ≤ u + a + 2 - run u x a := by omega
    have hmul : 2 * (u + a + 2 - run u x a) ≤
        2^(2^a) * (u + a + 2 - run u x a) :=
      Nat.mul_le_mul_right (u + a + 2 - run u x a) hp2
    omega

theorem same_orbit_dyadic_unified {u x a h0 L h1 : Nat}
    (hu : 1 ≤ u) (hxu : x ≤ u)
    (hposP : 0 < run u x (2^a))
    (hhL : h0 < L) (hbound : u + 2^a + L ≤ 2^h0)
    (heq : bits u x L = bits (u + 2^a) (run u x (2^a)) L)
    (hh1 : 1 ≤ h1) (hb1 : u + L ≤ 2^h1) :
    L < h0 + min (2^a) h1 := by
  have hposX : 0 < run u x a := pos_at_a_of_pos_shift hposP
  have hyu : run u x (2^a) ≤ u + 2^a := run_le_layer hxu (2^a)
  have htwo : L < h0 + h1 :=
    dyadic_two_scale_upper hu hxu hyu hhL hbound heq hposX hh1 hb1
  have hover : L < h0 + 2^a :=
    same_orbit_dyadic_overlap hu hxu hposP hhL hbound heq
  rcases Nat.le_total (2^a) h1 with hle | hle
  · rw [Nat.min_eq_left hle]
    exact hover
  · rw [Nat.min_eq_right hle]
    exact htwo

end RumorH1.SmallResidue
