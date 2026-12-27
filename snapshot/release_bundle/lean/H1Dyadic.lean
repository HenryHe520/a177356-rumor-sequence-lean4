import H1Bits

/-!
# A177356 H1 — round 5: dyadic agreement bound

Task A: if two orbit segments starting `p = 2^a` layers apart agree on their
next `2h` quotient bits, then a size bound on the layers is contradicted
(provided the first orbit is still positive after `a` steps).
-/
namespace RumorH1.Dyadic
open RumorH1 RumorH1.Four RumorH1.Bits

/-! ## Basic bit-list facts -/

theorem bits_length (t x : Nat) : ∀ k, (bits t x k).length = k := by
  intro k
  induction k generalizing t x with
  | zero => simp [bits]
  | succ k ih => simp [bits, ih]

theorem bits_len {t x : Nat} (_hx : x ≤ t) (k : Nat) : (bits t x k).length = k :=
  bits_length t x k

theorem bits_mem {t x : Nat} (hx : x ≤ t) (k : Nat) :
    ∀ q ∈ bits t x k, q = 0 ∨ q = 1 :=
  (bridge k t x hx).2.1

theorem bits_wvalid {t x : Nat} (hx : x ≤ t) (k : Nat) :
    WValid t x (bits t x k) :=
  (bridge k t x hx).2.2.1

theorem bits_wfollow {t x : Nat} (hx : x ≤ t) (k : Nat) :
    wfollow t x (bits t x k) = run t x k :=
  (bridge k t x hx).2.2.2

/-- Prefix of a bits list is the bits list of the shorter length. -/
theorem bits_take (t x : Nat) : ∀ {k n : Nat}, k ≤ n →
    (bits t x n).take k = bits t x k := by
  intro k
  induction k generalizing t x with
  | zero => intro n _; simp [bits]
  | succ k ih =>
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      simp only [bits, List.take_succ_cons]
      have hk : k ≤ m := by omega
      rw [ih (t := t+1) (x := 2*x%(t+1)) (n := m) hk]

/-- `bits` splits at any time `k`: the remaining bits are those of the state
`run t x k` at layer `t+k`. -/
theorem bits_append (t x k m : Nat) :
    bits t x (k+m) = bits t x k ++ bits (t+k) (run t x k) m := by
  induction k generalizing t x m with
  | zero => simp [bits, run]
  | succ k ih =>
    have h1 : k+1+m = (k+m)+1 := by omega
    have hr : run t x (k+1) = run (t+1) (2*x%(t+1)) k := restart t x k
    have ht : t + (k+1) = t+1+k := by omega
    rw [h1]
    simp only [bits, List.cons_append]
    rw [ih (t := t+1) (x := 2*x%(t+1)) (m := m)]
    rw [← hr, ← ht]

/-- `bits` after a restart is the suffix of the original bits. -/
theorem bits_suffix (t x k m : Nat) :
    bits (t+k) (run t x k) m = (bits t x (k+m)).drop k := by
  rw [bits_append]
  rw [List.drop_append_of_le_length (by simp [bits_length])]
  simp [bits_length]

/-- If `k ≤ n`, the first `k` bits agree whenever the first `n` bits agree. -/
theorem bits_prefix_eq {t1 x1 t2 x2 k n : Nat} (hk : k ≤ n)
    (h : bits t1 x1 n = bits t2 x2 n) : bits t1 x1 k = bits t2 x2 k := by
  have h1 := bits_take t1 x1 hk
  have h2 := bits_take t2 x2 hk
  calc bits t1 x1 k = (bits t1 x1 n).take k := h1.symm
    _ = (bits t2 x2 n).take k := by rw [h]
    _ = bits t2 x2 k := h2

/-! ## Coefficients of a genuine 0/1 word -/

theorem Cw_lt_pow (w : List Nat) (hw : ∀ q ∈ w, q = 0 ∨ q = 1) :
    Cw w < 2 ^ w.length := by
  induction w with
  | nil => simp [Cw]
  | cons q qs ih =>
    have hq := hw q (by simp)
    have hqs : ∀ z ∈ qs, z = 0 ∨ z = 1 := by
      intro z hz; exact hw z (by simp [hz])
    have hi := ih hqs
    rcases hq with hq0 | hq1
    · subst hq0
      simp only [Cw, Nat.zero_mul, Nat.zero_add, List.length_cons]
      have hle : 2 ^ qs.length ≤ 2 ^ (qs.length+1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      omega
    · subst hq1
      simp only [Cw, Nat.one_mul, List.length_cons]
      rw [Nat.pow_succ]
      omega

theorem Cw_eq_zero (w : List Nat) (hw : ∀ q ∈ w, q = 0 ∨ q = 1)
    (h0 : Cw w = 0) : ∀ q ∈ w, q = 0 := by
  induction w with
  | nil => intro q hq; simp at hq
  | cons a qs ih =>
    have ha := hw a (by simp)
    have hqs : ∀ z ∈ qs, z = 0 ∨ z = 1 := by
      intro z hz; exact hw z (by simp [hz])
    have hi := Cw_lt_pow qs hqs
    rcases ha with ha0 | ha1
    · subst ha0
      simp only [Cw, Nat.zero_mul, Nat.zero_add] at h0
      have hz := ih hqs h0
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · rfl
      · exact hz q hmem
    · subst ha1
      exfalso
      simp only [Cw, Nat.one_mul] at h0
      have hpos : 0 < 2 ^ qs.length := Nat.pow_pos (by decide : 0 < 2)
      omega

theorem Cw_eq_max (w : List Nat) (hw : ∀ q ∈ w, q = 0 ∨ q = 1)
    (hmax : Cw w = 2 ^ w.length - 1) : ∀ q ∈ w, q = 1 := by
  induction w with
  | nil => intro q hq; simp at hq
  | cons a qs ih =>
    have ha := hw a (by simp)
    have hqs : ∀ z ∈ qs, z = 0 ∨ z = 1 := by
      intro z hz; exact hw z (by simp [hz])
    have hi := Cw_lt_pow qs hqs
    have hpowpos : 0 < 2 ^ qs.length := Nat.pow_pos (by decide : 0 < 2)
    have hle : 2 ^ qs.length ≤ 2 ^ (qs.length+1) - 1 := by
      rw [Nat.pow_succ]
      omega
    rcases ha with ha0 | ha1
    · subst ha0
      exfalso
      simp only [Cw, Nat.zero_mul, Nat.zero_add, List.length_cons] at hmax
      omega
    · subst ha1
      simp only [Cw, Nat.one_mul, List.length_cons] at hmax
      rw [Nat.pow_succ] at hmax
      have hqmax : Cw qs = 2 ^ qs.length - 1 := by omega
      have hz := ih hqs hqmax
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · rfl
      · exact hz q hmem

/-- A 0/1 list whose coefficient is zero is a list of zeros. -/
theorem eq_replicate_zero_of_Cw_zero (w : List Nat)
    (hw : ∀ q ∈ w, q = 0 ∨ q = 1) (h0 : Cw w = 0) : w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a qs ih =>
    have ha : a = 0 := Cw_eq_zero (a::qs) hw h0 a (by simp)
    have hqs : ∀ z ∈ qs, z = 0 ∨ z = 1 := by
      intro z hz; exact hw z (by simp [hz])
    have h0q : Cw qs = 0 := by
      rw [ha] at h0
      simpa [Cw] using h0
    subst ha
    show 0 :: qs = List.replicate (0 :: qs).length 0
    rw [show (0 :: qs).length = qs.length + 1 from rfl, List.replicate_succ]
    exact congrArg (fun l => 0 :: l) (ih hqs h0q)

/-! ## Bounds and the signed difference formula -/

/-- Any state stays at most its current absolute layer. -/
theorem run_le_layer {t x : Nat} (hx : x ≤ t) : ∀ k, run t x k ≤ t+k := by
  intro k
  induction k with
  | zero => simpa [run] using hx
  | succ k ih =>
    have hlt : run t x (k+1) < t + (k+1) := by
      change (2 * run t x k) % (t + k + 1) < t + (k+1)
      have hm := Nat.mod_lt (2 * run t x k) (show 0 < t+k+1 by omega)
      omega
    omega

/-- Splitting an orbit at time `k`: the rest is the orbit of the state reached
at layer `t+k`. -/
theorem run_add (t x k m : Nat) :
    run t x (k+m) = run (t+k) (run t x k) m := by
  induction k generalizing t x m with
  | zero => simp [run]
  | succ k ih =>
    have h1 : k+1+m = (k+m)+1 := by omega
    have hr : run t x (k+1) = run (t+1) (2*x%(t+1)) k := restart t x k
    have ht : t + (k+1) = t+1+k := by omega
    rw [h1, restart, ih (t:=t+1) (x:=2*x%(t+1)) (m:=m), ← hr, ← ht]

theorem run_one_of_bit_zero {t x : Nat} (hx : x ≤ t) (hb : bit t x = 0) :
    run t x 1 = 2*x := by
  have hs := (step t x hx).2
  rw [hb] at hs
  have hw : wnext t x 0 = 2*x := by simp [wnext]
  rw [hw] at hs
  rw [run_one]
  exact hs.symm

theorem run_one_of_bit_one {t x : Nat} (hx : x ≤ t) (hb : bit t x = 1) :
    run t x 1 = 2*x - (t+1) := by
  have hs := (step t x hx).2
  rw [hb] at hs
  have hw : wnext t x 1 = 2*x - (t+1) := by simp [wnext]
  rw [hw] at hs
  rw [run_one]
  exact hs.symm

/-- If the first `k` quotient bits of a legal state are all zero, the orbit
just doubles `k` times. -/
theorem run_of_bits_zero {t x : Nat} (hx : x ≤ t) :
    ∀ k, (∀ q ∈ bits t x k, q = 0) → run t x k = 2^k * x := by
  intro k
  induction k generalizing t x with
  | zero => intro _; simp [run]
  | succ k ih =>
    intro hall
    have hb0 : bit t x = 0 := hall _ (by simp [bits])
    have hrest : ∀ q ∈ bits (t+1) (run t x 1) k, q = 0 := by
      intro q hq
      have hq' : q ∈ bits t x (k+1) := by
        rw [bits]
        exact List.mem_cons_of_mem _ (by simpa [run] using hq)
      exact hall q hq'
    have hstep := run_one_of_bit_zero hx hb0
    have hxb : run t x 1 ≤ t+1 := by
      simpa using run_le_layer hx 1
    have hxk := ih (t:=t+1) (x:=run t x 1) hxb hrest
    rw [show k+1 = 1+k by omega, run_add]
    rw [hxk, hstep]
    rw [show 1+k = k+1 by omega, Nat.pow_succ]
    grind

/-- If the first `k` quotient bits are all one, the mirror distance
`t+2-x` doubles at every step. -/
theorem mirror_of_bits_one {t x : Nat} (hx : x ≤ t) :
    ∀ k, (∀ q ∈ bits t x k, q = 1) →
      t + k + 2 - run t x k = 2^k * (t + 2 - x) := by
  intro k
  induction k generalizing t x with
  | zero => intro _; simp [run]
  | succ k ih =>
    intro hall
    have hb1 : bit t x = 1 := hall _ (by simp [bits])
    have hrest : ∀ q ∈ bits (t+1) (run t x 1) k, q = 1 := by
      intro q hq
      have hq' : q ∈ bits t x (k+1) := by
        rw [bits]
        exact List.mem_cons_of_mem _ (by simpa [run] using hq)
      exact hall q hq'
    have hstep := run_one_of_bit_one hx hb1
    have hxb : run t x 1 ≤ t+1 := by
      simpa using run_le_layer hx 1
    have hxk := ih (t:=t+1) (x:=run t x 1) hxb hrest
    have hrun : run t x (k+1) = run (t+1) (run t x 1) k := by
      rw [show k+1 = 1+k by omega, run_add]
    have hB1 : (t+1)+2 - run t x 1 = 2*(t+2-x) := by
      have hge : t+1 ≤ 2*x := by
        unfold bit at hb1
        split at hb1 <;> omega
      rw [hstep]; omega
    calc
      t + (k+1) + 2 - run t x (k+1)
          = (t+1) + k + 2 - run (t+1) (run t x 1) k := by
            rw [hrun]; omega
      _ = 2^k * ((t+1)+2 - run t x 1) := hxk
      _ = 2^k * (2*(t+2-x)) := by rw [hB1]
      _ = 2^(k+1) * (t+2-x) := by
            rw [show k+1 = k+1 by rfl, Nat.pow_succ]; grind

/-- Difference of two orbits started `p` layers apart, assuming they use the
same first `k` quotient bits:
`Y_k - X_k = 2^k (y-x) - p C(bits)`. -/
theorem run_diff_affine {t p x y k : Nat} (hx : x ≤ t) (hy : y ≤ t+p)
    (hb : bits t x k = bits (t+p) y k) :
    (run (t+p) y k : Int) - (run t x k : Int) =
      ((2^k : Nat) : Int) * ((y : Int) - (x : Int)) -
        (p : Int) * (Cw (bits t x k) : Int) := by
  have hX := run_affine t x k hx
  have hY0 := run_affine (t+p) y k hy
  rw [← hb] at hY0
  have hXZ : (run t x k : Int) + (Cw (bits t x k) : Int) * (t : Int) +
      (Dw (bits t x k) : Int) = ((2^k : Nat) : Int) * (x : Int) := by
    exact_mod_cast hX
  have hYZ : (run (t+p) y k : Int) + (Cw (bits t x k) : Int) * ((t+p : Nat) : Int) +
      (Dw (bits t x k) : Int) = ((2^k : Nat) : Int) * (y : Int) := by
    exact_mod_cast hY0
  have htcast : ((t+p : Nat) : Int) = (t : Int) + (p : Int) := by omega
  rw [htcast] at hYZ
  grind

/-! ## Pure integer arithmetic of the middle block -/

/-- If the final difference is `p(2^r j - C_r)` and lies strictly between
`-2^h` and `2^h`, with `p*2^r=2^h`, `0≤C_r<2^r`, then `j=0` or `j=1`. -/
theorem mid_pair_int {p h r : Nat} {j : Int} {Cr : Nat}
    (hp : 0 < p) (hpr : (p : Int) * ((2^r : Nat) : Int) = ((2^h : Nat) : Int))
    (hCr : (Cr : Int) < ((2^r : Nat) : Int))
    (hlo : -((2^h : Nat) : Int) <
      (p : Int) * (((2^r : Nat) : Int) * j - (Cr : Int)))
    (hhi : (p : Int) * (((2^r : Nat) : Int) * j - (Cr : Int)) <
      ((2^h : Nat) : Int)) :
    j = 0 ∨ j = 1 := by
  have hCr0 : (0 : Int) ≤ (Cr : Int) := by exact_mod_cast Nat.zero_le Cr
  have hpI : (0 : Int) < (p : Int) := by exact_mod_cast hp
  have hpowpos : (0 : Int) < ((2^r : Nat) : Int) := by
    have := Nat.pow_pos (a := 2) (n := r) (by decide : 0 < 2)
    exact_mod_cast this
  -- cancel the positive factor p from both inequalities
  have hlowA : -((2^r : Nat) : Int) < ((2^r : Nat) : Int) * j - (Cr : Int) := by
    have hmul : (p : Int) * (-((2^r : Nat) : Int)) <
        (p : Int) * (((2^r : Nat) : Int) * j - (Cr : Int)) := by
      have heq : (p : Int) * (-((2^r : Nat) : Int)) = -((2^h : Nat) : Int) := by
        rw [← hpr]; grind
      rwa [heq]
    exact (Int.mul_lt_mul_left hpI).mp hmul
  have hhighA : ((2^r : Nat) : Int) * j - (Cr : Int) < ((2^r : Nat) : Int) := by
    have hmul : (p : Int) * (((2^r : Nat) : Int) * j - (Cr : Int)) <
        (p : Int) * ((2^r : Nat) : Int) := by
      rwa [hpr]
    exact (Int.mul_lt_mul_left hpI).mp hmul
  apply Classical.byContradiction
  intro hne
  have hj0 : j ≠ 0 := by intro hj; exact hne (Or.inl hj)
  have hj1 : j ≠ 1 := by intro hj; exact hne (Or.inr hj)
  have hcases : j ≤ -1 ∨ 2 ≤ j := by omega
  rcases hcases with hle | hge
  · have hm := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hpowpos)
    simp only [Int.mul_neg, Int.mul_one] at hm
    omega
  · have hm := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hpowpos)
    have h2 : (2:Int) * ((2^r : Nat) : Int) ≤ ((2^r : Nat) : Int) * j := by
      simpa [Int.mul_comm] using hm
    omega

/-- If `0≤C<B`, `B>0` and `B*K=C`, then `K=0` and `C=0`. -/
theorem int_mul_eq_zero_bounds {B K : Int} {C : Nat}
    (hB : 0 < B) (hC : (C : Int) < B) (hK : B * K = (C : Int)) :
    K = 0 ∧ (C : Int) = 0 := by
  have hC0 : (0 : Int) ≤ (C : Int) := by exact_mod_cast Nat.zero_le C
  have hK0 : K = 0 := by
    apply Classical.byContradiction
    intro hne
    have hcases : K ≤ -1 ∨ 1 ≤ K := by omega
    rcases hcases with hle | hge
    · have hm := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hB)
      simp only [Int.mul_neg, Int.mul_one] at hm
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hB)
      simp only [Int.mul_one] at hm
      omega
  subst hK0
  simp at hK
  exact ⟨rfl, by omega⟩

/-- If `0≤C<B`, `B>0` and `B*K-C=1`, then `K=1` and `C=B-1`. -/
theorem int_mul_eq_one_bounds {B K : Int} {C : Nat}
    (hB : 0 < B) (hC : (C : Int) < B) (hK : B * K - (C : Int) = 1) :
    K = 1 ∧ (C : Int) = B - 1 := by
  have hC0 : (0 : Int) ≤ (C : Int) := by exact_mod_cast Nat.zero_le C
  have hK1 : K = 1 := by
    apply Classical.byContradiction
    intro hne
    have hcases : K ≤ 0 ∨ 2 ≤ K := by omega
    rcases hcases with hle | hge
    · have hm := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hB)
      simp only [Int.mul_zero] at hm
      omega
    · have hm := Int.mul_le_mul_of_nonneg_left hge (Int.le_of_lt hB)
      have h2 : (2:Int) * B ≤ B * K := by
        simpa [Int.mul_comm] using hm
      omega
  subst hK1
  simp only [Int.mul_one] at hK
  exact ⟨rfl, by omega⟩


/-! ## Task A: the dyadic agreement bound -/

/-- Exact target from `H1_round5.md`. -/
def DyadicTarget : Prop :=
  ∀ u x y a h : Nat,
    0 < x → x ≤ u → 0 < y → y ≤ u + 2^a →
    0 < h → u + 2^a + 2*h + 1 < 2^h →
    0 < run u x a →
    bits u x (2*h) ≠ bits (u + 2^a) y (2*h)

/-- **Task A main theorem.** Two legal orbits starting `2^a` layers apart
cannot share `2h` quotient bits under the stated layer-size bound, provided
the first orbit is still positive after `a` steps. -/
theorem dyadic_target : DyadicTarget := by
  intro u x y a h hx0 hxu hy0 hyu hh hbound hposX heq
  let p : Nat := 2^a
  have hp_pos : 0 < p := Nat.pow_pos (by decide : 0 < 2)
  have hyu' : y ≤ u+p := hyu
  have ha_lt_h : a < h := by
    apply Classical.byContradiction
    intro hnot
    have hle : h ≤ a := by omega
    have hpge : 2^h ≤ p := Nat.pow_le_pow_right (by decide : 0 < 2) hle
    omega
  have ha_le_h : a ≤ h := by omega
  have ha_le_2h : a ≤ 2*h := by omega
  -- common prefix of length a and first signed difference
  have hprefA : bits u x a = bits (u+p) y a :=
    bits_prefix_eq (t1:=u) (x1:=x) (t2:=u+p) (x2:=y) (k:=a) (n:=2*h) ha_le_2h heq
  have hdelA := run_diff_affine (t:=u) (p:=p) (x:=x) (y:=y) (k:=a) hxu hyu' hprefA
  let Xa := run u x a
  let Ya := run (u+p) y a
  let K : Int := (y : Int) - (x : Int) - (Cw (bits u x a) : Int)
  have hDa : (Ya : Int) - (Xa : Int) = (p : Int) * K := by
    dsimp only [Xa, Ya, K, p] at hdelA ⊢
    grind
  have hXa_le : Xa ≤ u+a := by
    dsimp only [Xa]; exact run_le_layer hxu a
  have hYa_le : Ya ≤ (u+a)+p := by
    dsimp only [Ya]
    have := run_le_layer hyu' a
    omega
  -- equal suffix after a steps
  have hsufA : bits (u+a) Xa (2*h-a) = (bits u x (2*h)).drop a := by
    have hs := bits_suffix u x a (2*h-a)
    rw [show a + (2*h-a) = 2*h by omega] at hs
    simpa [Xa] using hs
  have hsufB : bits ((u+a)+p) Ya (2*h-a) = (bits (u+p) y (2*h)).drop a := by
    have hs := bits_suffix (u+p) y a (2*h-a)
    rw [show a + (2*h-a) = 2*h by omega] at hs
    rw [show (u+p)+a = (u+a)+p by omega] at hs
    simpa [Ya] using hs
  have htail_eq : bits (u+a) Xa (2*h-a) = bits ((u+a)+p) Ya (2*h-a) := by
    rw [hsufA, hsufB, heq]
  have hh_le_tail : h ≤ 2*h-a := by omega
  have hmid_eq : bits (u+a) Xa h = bits ((u+a)+p) Ya h :=
    bits_prefix_eq (t1:=u+a) (x1:=Xa) (t2:=(u+a)+p) (x2:=Ya) (k:=h) (n:=2*h-a)
      hh_le_tail htail_eq
  -- difference after a+h steps
  let Xh := run (u+a) Xa h
  let Yh := run ((u+a)+p) Ya h
  let Cmid : Nat := Cw (bits (u+a) Xa h)
  have hdelmid := run_diff_affine (t:=u+a) (p:=p) (x:=Xa) (y:=Ya) (k:=h) hXa_le hYa_le hmid_eq
  let J : Int := ((2^h : Nat) : Int) * K - (Cmid : Int)
  have hDmid : (Yh : Int) - (Xh : Int) = (p : Int) * J := by
    dsimp only [Xh, Yh, Cmid, J] at hdelmid ⊢
    grind
  -- last block of length r=h-a
  let r : Nat := h-a
  let Cr : Nat := Cw (bits ((u+a)+h) Xh r)
  have hsuffixR : bits ((u+a)+h) Xh r = bits (((u+a)+h)+p) Yh r := by
    have h1 := bits_suffix (u+a) Xa h r
    have h2 := bits_suffix ((u+a)+p) Ya h r
    rw [show h+r = 2*h-a by dsimp [r]; omega] at h1 h2
    have hshift : ((u+a)+p)+h = ((u+a)+h)+p := by omega
    rw [hshift] at h2
    rw [h1, h2]
    simpa [Xh, Yh] using congrArg (fun l => l.drop h) htail_eq
  have hxR : Xh ≤ (u+a)+h := by
    dsimp only [Xh]; exact run_le_layer hXa_le h
  have hyR : Yh ≤ ((u+a)+h)+p := by
    dsimp only [Yh]
    have := run_le_layer hYa_le h
    omega
  have hdelR := run_diff_affine (t:=(u+a)+h) (p:=p) (x:=Xh) (y:=Yh) (k:=r) hxR hyR hsuffixR
  -- identify the final states with the original 2h-step states
  have hXend : run ((u+a)+h) Xh r = run u x (2*h) := by
    have h1 := run_add u x a h
    have h2 := run_add u x (a+h) r
    rw [show a+h+r = 2*h by dsimp [r]; omega] at h2
    rw [h2, show u+(a+h) = (u+a)+h by omega]
    have hstate : run u x (a+h) = Xh := by
      simpa [Xh, Xa] using h1
    rw [hstate]
  have hYend : run (((u+a)+h)+p) Yh r = run (u+p) y (2*h) := by
    have h1 := run_add (u+p) y a h
    have h2 := run_add (u+p) y (a+h) r
    rw [show a+h+r = 2*h by dsimp [r]; omega] at h2
    rw [h2, show (u+p)+(a+h) = ((u+a)+h)+p by omega]
    have hstate : run (u+p) y (a+h) = Yh := by
      rw [h1]
      have hshift : (u+p)+a = (u+a)+p := by omega
      simpa [Yh, Ya] using congrArg (fun z => run z (run (u+p) y a) h) hshift
    rw [hstate]
  -- algebraic final difference
  have hDfinal : (run (u+p) y (2*h) : Int) - (run u x (2*h) : Int) =
      (p : Int) * (((2^r : Nat) : Int) * J - (Cr : Int)) := by
    dsimp only [Cr] at hdelR ⊢
    rw [← hYend, ← hXend, hdelR]
    rw [hDmid]
    grind
  have hpowrel : p * 2^r = 2^h := by
    dsimp only [p, r]
    rw [← Nat.pow_add]
    congr 1
    omega
  have hprInt : (p : Int) * ((2^r : Nat) : Int) = ((2^h : Nat) : Int) := by
    exact_mod_cast hpowrel
  have hCr_mem : ∀ q ∈ bits ((u+a)+h) Xh r, q = 0 ∨ q = 1 := bits_mem hxR r
  have hCr_ltN : Cr < 2^r := by
    have := Cw_lt_pow (bits ((u+a)+h) Xh r) hCr_mem
    simpa [Cr, bits_len hxR r] using this
  have hCr_lt : (Cr : Int) < ((2^r : Nat) : Int) := by exact_mod_cast hCr_ltN
  -- bounds from legality
  have hXend_le : run u x (2*h) ≤ u+2*h := run_le_layer hxu (2*h)
  have hYend_le : run (u+p) y (2*h) ≤ u+p+2*h := run_le_layer hyu' (2*h)
  have hXend_lt : run u x (2*h) < 2^h := by omega
  have hYend_lt : run (u+p) y (2*h) < 2^h := by omega
  have hHpos : (0 : Int) < ((2^h : Nat) : Int) := by
    have := Nat.pow_pos (a := 2) (n := h) (by decide : 0 < 2)
    exact_mod_cast this
  have hlo : -((2^h : Nat) : Int) <
      (p : Int) * (((2^r : Nat) : Int) * J - (Cr : Int)) := by
    rw [← hDfinal]
    have hXltI : (run u x (2*h) : Int) < ((2^h : Nat) : Int) := by exact_mod_cast hXend_lt
    have hY0I : (0 : Int) ≤ (run (u+p) y (2*h) : Int) := by exact_mod_cast Nat.zero_le _
    omega
  have hhi : (p : Int) * (((2^r : Nat) : Int) * J - (Cr : Int)) <
      ((2^h : Nat) : Int) := by
    rw [← hDfinal]
    have hYltI : (run (u+p) y (2*h) : Int) < ((2^h : Nat) : Int) := by exact_mod_cast hYend_lt
    have hX0I : (0 : Int) ≤ (run u x (2*h) : Int) := by exact_mod_cast Nat.zero_le _
    omega
  have hj : J = 0 ∨ J = 1 :=
    mid_pair_int hp_pos hprInt hCr_lt hlo hhi
  -- C_mid bounds
  have hCmid_mem : ∀ q ∈ bits (u+a) Xa h, q = 0 ∨ q = 1 := bits_mem hXa_le h
  have hCmid_ltN : Cmid < 2^h := by
    have := Cw_lt_pow (bits (u+a) Xa h) hCmid_mem
    simpa [Cmid, bits_len hXa_le h] using this
  have hCmid_lt : (Cmid : Int) < ((2^h : Nat) : Int) := by exact_mod_cast hCmid_ltN
  have hHpos' : (0 : Int) < ((2^h : Nat) : Int) := hHpos
  have hXa_pos : 0 < Xa := by dsimp only [Xa]; exact hposX
  have hpowpos : 0 < 2^h := Nat.pow_pos (by decide : 0 < 2)
  rcases hj with hj0 | hj1
  · -- middle block all zero
    have hJK : ((2^h : Nat) : Int) * K = (Cmid : Int) := by
      dsimp only [J] at hj0
      omega
    have hbnd := int_mul_eq_zero_bounds (B:=((2^h : Nat) : Int)) (K:=K) (C:=Cmid) hHpos' hCmid_lt hJK
    have hC0 : Cmid = 0 := by
      have : (Cmid : Int) = 0 := hbnd.2
      exact_mod_cast this
    have hzeroBits : ∀ q ∈ bits (u+a) Xa h, q = 0 := by
      apply Cw_eq_zero
      · exact hCmid_mem
      · dsimp only [Cmid] at hC0 ⊢
        exact hC0
    have hrunZ := run_of_bits_zero hXa_le h hzeroBits
    have hXh_ge : 2^h ≤ Xh := by
      dsimp only [Xh]
      rw [hrunZ]
      have : 2^h * 1 ≤ 2^h * Xa := Nat.mul_le_mul_left _ hXa_pos
      simpa using this
    have hXh_le : Xh ≤ u+a+h := by
      dsimp only [Xh]; exact run_le_layer hXa_le h
    omega
  · -- middle block all one
    have hJK : ((2^h : Nat) : Int) * K - (Cmid : Int) = 1 := by
      dsimp only [J] at hj1
      omega
    have hbnd := int_mul_eq_one_bounds (B:=((2^h : Nat) : Int)) (K:=K) (C:=Cmid) hHpos' hCmid_lt hJK
    have hCmax : Cmid = 2^h - 1 := by
      have hcast : (Cmid : Int) = ((2^h : Nat) : Int) - 1 := hbnd.2
      omega
    have honeBits : ∀ q ∈ bits (u+a) Xa h, q = 1 := by
      apply Cw_eq_max
      · exact hCmid_mem
      · dsimp only [Cmid] at hCmax ⊢
        simpa [bits_len hXa_le h] using hCmax
    have hm := mirror_of_bits_one hXa_le h honeBits
    -- hm : (u+a)+h+2 - Xh = 2^h * ((u+a)+2-Xa)
    have hBge : 2 ≤ (u+a)+2-Xa := by omega
    have hRge : 2^(h+1) ≤ (u+a)+h+2 - Xh := by
      rw [hm]
      have := Nat.mul_le_mul_left (2^h) hBge
      rw [Nat.pow_succ]
      -- 2^h * 2 equals 2^h * 2
      simpa [Nat.mul_comm] using this
    have hRle : (u+a)+h+2 - Xh ≤ (u+a)+h+2 := Nat.sub_le _ _
    have hUpper : (u+a)+h+2 < 2^h := by omega
    have hpowle : 2^h ≤ 2^(h+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega


end RumorH1.Dyadic
