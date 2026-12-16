import H1ExitSieve

/-!
# A177356 H1 — round 21: omission coding and dyadic residue packing

This file develops the quotient-bit omission coding (`code`, `slots`),
the tower height that forces at least `k` omissions, and the injective
labels at one observation layer.  The final two-window packing theorem
packages the whole doubled interval.
-/
namespace RumorH1.ResiduePack
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.ExitRecurrence
  RumorH1.ExitSieve

def height : Nat → Nat
  | 0 => 0
  | k + 1 => height k + 2 ^ height k

def slots (A : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => if 2 ^ (n + 1) ∣ A + (n + 1) then slots A n else 2 * slots A n

def code (A x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      if 2 ^ (n + 1) ∣ A + (n + 1) then code A x n
      else 2 * code A x n + digit A x n

private theorem digit_binary_pack (A x n : Nat) :
    digit A x n = 0 ∨ digit A x n = 1 := by
  unfold digit bit
  by_cases h : 2 * run A x n < A + n + 1
  · simp [h]
  · simp [h]

private theorem digit_le_one_pack (A x n : Nat) : digit A x n ≤ 1 := by
  rcases digit_binary_pack A x n with h | h <;> omega

private theorem run_step_sum {A x i : Nat} (hx : x ≤ A) :
    2 * run A x i = run A x (i + 1) + digit A x i * (A + i + 1) := by
  have hz := run_le_layer hx i
  have hb := RumorH1.Bits.step (A + i) (run A x i) hz
  have hrun : run A x (i + 1) = run (A + i) (run A x i) 1 := run_add A x i 1
  have hw : run A x (i + 1) =
      2 * run A x i - digit A x i * (A + i + 1) := by
    rw [hrun, run_one]
    have hb2 := hb.2
    unfold RumorH1.Four.wnext at hb2
    exact hb2.symm
  have hble : digit A x i * (A + i + 1) ≤ 2 * run A x i := hb.1
  omega

private theorem int_dvd_of_nat_mod_eq {a b p : Nat} (h : a % p = b % p) :
    ((p : Nat) : Int) ∣ ((a : Int) - (b : Int)) := by
  have hc : ((a % p : Nat) : Int) = ((b % p : Nat) : Int) := by
    exact_mod_cast h
  rw [Int.natCast_emod, Int.natCast_emod] at hc
  rw [Int.dvd_iff_emod_eq_zero]
  exact (Int.emod_eq_emod_iff_emod_sub_eq_zero).mp hc

private theorem nat_mod_eq_of_int_dvd {a b p : Nat} (_hp : 0 < p)
    (hd : ((p : Nat) : Int) ∣ ((a : Int) - (b : Int))) :
    a % p = b % p := by
  have hzero : ((a : Int) - (b : Int)) % ((p : Nat) : Int) = 0 :=
    (Int.dvd_iff_emod_eq_zero).mp hd
  have hc : (a : Int) % ((p : Nat) : Int) = (b : Int) % ((p : Nat) : Int) :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero).mpr hzero
  rw [← Int.natCast_emod, ← Int.natCast_emod] at hc
  exact_mod_cast hc

theorem code_lt (A x n : Nat) : code A x n < slots A n := by
  induction n with
  | zero => simp [code, slots]
  | succ n ih =>
    by_cases hdiv : 2 ^ (n + 1) ∣ A + (n + 1)
    · simp [code, slots, hdiv, ih]
    · have hd := digit_le_one_pack A x n
      simp [code, slots, hdiv]
      omega

theorem code_mod {A x y n : Nat} (hx : x ≤ A) (hy : y ≤ A)
    (he : code A x n = code A y n) :
    run A x n % (2^n) = run A y n % (2^n) := by
  induction n with
  | zero =>
    rw [Nat.mod_one, Nat.mod_one]
  | succ n ih =>
    let vx := run A x n
    let vy := run A y n
    let vx1 := run A x (n + 1)
    let vy1 := run A y (n + 1)
    let bx := digit A x n
    let byy := digit A y n
    let L := A + (n + 1)
    have hrecx := run_step_sum (A := A) (x := x) (i := n) hx
    have hrecy := run_step_sum (A := A) (x := y) (i := n) hy
    have hrecxI : (vx1 : Int) = 2 * (vx : Int) - (bx : Int) * (L : Int) := by
      have h : 2 * (vx : Int) = (vx1 : Int) + (bx : Int) * (L : Int) := by
        exact_mod_cast hrecx
      omega
    have hrecyI : (vy1 : Int) = 2 * (vy : Int) - (byy : Int) * (L : Int) := by
      have h : 2 * (vy : Int) = (vy1 : Int) + (byy : Int) * (L : Int) := by
        exact_mod_cast hrecy
      omega
    have hpowI : ((2 ^ (n + 1) : Nat) : Int) = 2 * ((2^n : Nat) : Int) := by
      have hpowNat : 2 ^ (n + 1) = 2 * 2^n := by
        rw [Nat.pow_succ, Nat.mul_comm]
      exact_mod_cast hpowNat
    apply nat_mod_eq_of_int_dvd (p := 2 ^ (n + 1))
      (Nat.pow_pos (by decide : 0 < 2))
    by_cases hdiv : 2 ^ (n + 1) ∣ A + (n + 1)
    · have hcx : code A x (n + 1) = code A x n := by simp [code, hdiv]
      have hcy : code A y (n + 1) = code A y n := by simp [code, hdiv]
      have hen : code A x n = code A y n := by
        rw [hcx, hcy] at he
        exact he
      have hdn := ih hen
      have hdvdn : ((2^n : Nat) : Int) ∣ ((vx : Int) - (vy : Int)) :=
        int_dvd_of_nat_mod_eq hdn
      rcases hdvdn with ⟨q, hq⟩
      rcases Int.ofNat_dvd.mpr hdiv with ⟨r, hr⟩
      refine ⟨q - ((bx : Int) - (byy : Int)) * r, ?_⟩
      have hdiff : (vx1 : Int) - (vy1 : Int) =
          2 * ((vx : Int) - (vy : Int)) -
            ((bx : Int) - (byy : Int)) * (L : Int) := by
        rw [hrecxI, hrecyI]
        rw [Int.sub_mul]
        omega
      rw [hdiff, hq]
      have hrL : (L : Int) = ((2 ^ (n + 1) : Nat) : Int) * r := hr
      rw [hrL, hpowI]
      grind
    · have hcodeEq : 2 * code A x n + bx = 2 * code A y n + byy := by
        simpa [code, hdiv, bx, byy] using he
      have hbxle := digit_le_one_pack A x n
      have hbyle := digit_le_one_pack A y n
      have hcode_n : code A x n = code A y n := by omega
      have hbit : bx = byy := by omega
      have hdn := ih hcode_n
      have hdvdn := int_dvd_of_nat_mod_eq hdn
      rcases hdvdn with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hdiff : (vx1 : Int) - (vy1 : Int) =
          2 * ((vx : Int) - (vy : Int)) -
            ((bx : Int) - (byy : Int)) * (L : Int) := by
        rw [hrecxI, hrecyI]
        rw [Int.sub_mul]
        omega
      have hbitI : (bx : Int) = (byy : Int) := by exact_mod_cast hbit
      rw [hdiff, hq, hbitI]
      rw [hpowI]
      grind

private theorem slots_step_le (A n : Nat) :
    slots A (n + 1) ≤ 2 * slots A n := by
  by_cases hdiv : 2 ^ (n + 1) ∣ A + (n + 1)
  · simp [slots, hdiv]
    omega
  · simp [slots, hdiv]

private theorem slots_run_le (A n d : Nat) :
    slots A (n + d) ≤ 2^d * slots A n := by
  induction d generalizing n with
  | zero => simp
  | succ d ih =>
    have h1 := slots_step_le A (n + d)
    have h2 := ih (n := n)
    have hpow : 2^(d + 1) = 2^d * 2 := Nat.pow_succ _ _
    calc
      slots A (n + (d + 1)) = slots A ((n + d) + 1) := rfl
      _ ≤ 2 * slots A (n + d) := h1
      _ ≤ 2 * (2^d * slots A n) := Nat.mul_le_mul_left 2 h2
      _ = 2^(d + 1) * slots A n := by
        rw [hpow]
        grind

theorem slots_growth (A n m : Nat) (hnm : n ≤ m) :
    slots A m ≤ 2^(m - n) * slots A n := by
  have hm : m = n + (m - n) := by omega
  have hsub : n + (m - n) - n = m - n := by omega
  rw [hm, hsub]
  exact slots_run_le A n (m - n)

private theorem slots_step_eq_of_dvd {A n : Nat}
    (hdiv : 2 ^ (n + 1) ∣ A + (n + 1)) :
    slots A (n + 1) = slots A n := by
  simp [slots, hdiv]

private theorem pow_two_mono {d h : Nat} (hdh : d ≤ h) :
    2^d ∣ 2^h := Nat.pow_dvd_pow 2 hdh

theorem slots_height {A k : Nat}
    (ha : 2^(height k) ∣ A + height k) :
    2^k * slots A (height k) ≤ 2^(height k) := by
  induction k generalizing A with
  | zero =>
    simp [height, slots]
  | succ k ih =>
    let d := height k
    let h := height (k + 1)
    have hhdef : h = d + 2^d := by dsimp only [h, d, height]
    have hpowd_pos : 1 ≤ 2^d := Nat.pow_pos (by decide : 0 < 2)
    have hd_le_h : d ≤ h := by omega
    have hpowdvd : 2^d ∣ 2^h := pow_two_mono hd_le_h
    have hdvd_Ah : 2^d ∣ A + h := Nat.dvd_trans hpowdvd ha
    have hge : 2^d ≤ A + h := by
      have hle : 2^d ≤ h := by omega
      omega
    have hsub := Nat.dvd_sub hdvd_Ah (Nat.dvd_refl (2^d))
    have hsubEq : A + h - 2^d = A + d := by omega
    have hAdvd : 2^d ∣ A + d := by
      rwa [hsubEq] at hsub
    have hih := ih (A := A) hAdvd
    have hlast : slots A h = slots A (h - 1) := by
      have hsucc : h = (h - 1) + 1 := by omega
      rw [hsucc]
      apply slots_step_eq_of_dvd
      rwa [← hsucc]
    have hd_le_pred : d ≤ h - 1 := by omega
    have hgrow : slots A (h - 1) ≤ 2^((h - 1) - d) * slots A d :=
      slots_growth A d (h - 1) hd_le_pred
    have hexp : (h - 1) - d = 2^d - 1 := by omega
    rw [hexp] at hgrow
    have hSpred : slots A h ≤ 2^(2^d - 1) * slots A d := by
      rw [hlast]
      exact hgrow
    have hpow_split : 2^(k + 1) = 2 * 2^k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hmain : 2^(k + 1) * slots A h ≤
        2 * 2^k * (2^(2^d - 1) * slots A d) := by
      rw [hpow_split]
      exact Nat.mul_le_mul_left (2 * 2^k) hSpred
    have hpow_om : 2 * 2^(2^d - 1) = 2^(2^d) := by
      have hpos : 1 ≤ 2^d := hpowd_pos
      have hplus : 2^d = (2^d - 1) + 1 := by omega
      calc
        2 * 2^(2^d - 1) = 2^1 * 2^(2^d - 1) := by simp
        _ = 2^(1 + (2^d - 1)) := (Nat.pow_add 2 1 (2^d - 1)).symm
        _ = 2^(2^d) := by congr 1; omega
    have hrewrite : 2 * 2^k * (2^(2^d - 1) * slots A d) =
        2^(2^d) * (2^k * slots A d) := by
      -- move powers and use 2 * 2^(2^d - 1) = 2^(2^d)
      calc
        2 * 2^k * (2^(2^d - 1) * slots A d)
            = 2^k * ((2 * 2^(2^d - 1)) * slots A d) := by
              grind
        _ = 2^k * (2^(2^d) * slots A d) := by rw [hpow_om]
        _ = 2^(2^d) * (2^k * slots A d) := by grind
    have hle2 : 2^(2^d) * (2^k * slots A d) ≤ 2^(2^d) * 2^d := by
      exact Nat.mul_le_mul_left _ hih
    have hfinal : 2^(2^d) * 2^d = 2^h := by
      rw [hhdef, Nat.add_comm d (2^d)]
      exact (Nat.pow_add 2 (2^d) d).symm
    calc
      2^(k + 1) * slots A h
          ≤ 2 * 2^k * (2^(2^d - 1) * slots A d) := hmain
      _ = 2^(2^d) * (2^k * slots A d) := hrewrite
      _ ≤ 2^(2^d) * 2^d := hle2
      _ = 2^h := hfinal

def capacity (A h : Nat) : Nat :=
  ((A + h) / 2^h) * slots A h

def label (A h t x : Nat) : Nat :=
  (posAt (A + h) t x / 2^h) * slots A h +
  code A (posAt A t x) h

private theorem posAt_eq_run_at {A t x : Nat} (ht : t ≤ A) (h : Nat) :
    posAt (A + h) t x = run A (posAt A t x) h := by
  unfold posAt
  have hsub : A + h - t = (A - t) + h := by omega
  rw [hsub, run_add t x (A - t) h]
  have htA : t + (A - t) = A := by omega
  rw [htA]

private theorem posAt_le (A t x : Nat) (hxt : x ≤ t) (ht : t ≤ A) :
    posAt A t x ≤ A := by
  unfold posAt
  have h := run_le_layer (t := t) (x := x) hxt (A - t)
  omega

private theorem label_div_eq {A h t x : Nat} (_hh : 1 ≤ h) :
    label A h t x / slots A h = posAt (A + h) t x / 2^h := by
  let S := slots A h
  let q := posAt (A + h) t x / 2^h
  let c := code A (posAt A t x) h
  have hSpos : 0 < S := by
    have hlt := code_lt A (posAt A t x) h
    omega
  have hc : c < S := code_lt A (posAt A t x) h
  have hlabel : label A h t x = q * S + c := rfl
  rw [hlabel]
  rw [Nat.add_comm (q * S) c, Nat.add_mul_div_right c q hSpos]
  have hcdiv : c / S = 0 := Nat.div_eq_of_lt hc
  rw [hcdiv]
  omega

theorem label_lt {A h t x : Nat} (hh : 1 ≤ h)
    (ha : 2^h ∣ A + h) (ht : t ≤ A) (_hk : Kept t x) :
    label A h t x < capacity A h := by
  let P := 2^h
  let S := slots A h
  let v := posAt (A + h) t x
  let c := posAt A t x
  let cd := code A c h
  have hPpos : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have hvlt : v < A + h := by
    dsimp only [v]
    unfold posAt
    have hraw := RumorH1.SmallResidue.run_lt_layer (t := t) (x := x)
      (k := A + h - t) (by omega)
    have hidx : t + (A + h - t) = A + h := by omega
    rwa [hidx] at hraw
  rcases ha with ⟨q, hq⟩
  have hqeq : (A + h) / P = q := by
    rw [hq]
    exact Nat.mul_div_cancel_left q hPpos
  have hvdiv : v / P < q := by
    have hvlt' : v < P * q := by
      rw [hq] at hvlt
      exact hvlt
    exact Nat.div_lt_of_lt_mul hvlt'
  have hqv : v / P < (A + h) / P := by
    rwa [hqeq]
  have hcdlt : cd < S := code_lt A c h
  have hstrict : (v / P) * S + cd < (v / P) * S + S :=
    Nat.add_lt_add_left hcdlt _
  have hstep : (v / P) * S + S = (v / P + 1) * S := by
    rw [Nat.add_mul, Nat.one_mul]
  have hle : (v / P + 1) * S ≤ ((A + h) / P) * S :=
    Nat.mul_le_mul_right S (Nat.succ_le_of_lt hqv)
  have hres : (v / P) * S + cd < ((A + h) / P) * S := by
    rw [← hstep] at hle
    omega
  simpa [label, capacity, P, S, v, c, cd] using hres

theorem label_inj {A h t x u y : Nat} (hh : 1 ≤ h)
    (ht : t ≤ A) (hu : u ≤ A) (ht' : A+h ≤ 2*t) (hu' : A+h ≤ 2*u)
    (hx : Kept t x) (hy : Kept u y)
    (he : label A h t x = label A h u y) :
    t = u ∧ x = y := by
  let P := 2^h
  let S := slots A h
  let v := posAt (A + h) t x
  let w := posAt (A + h) u y
  let c := posAt A t x
  let d := posAt A u y
  let cx := code A c h
  let cy := code A d h
  have hcxlt : cx < S := code_lt A c h
  have hcylt : cy < S := code_lt A d h
  have hSpos : 0 < S := by omega
  have hqx : label A h t x / S = v / P := by
    simpa [label, P, S, v, c, cx] using
      (label_div_eq (A := A) (h := h) (t := t) (x := x) hh)
  have hqy : label A h u y / S = w / P := by
    simpa [label, P, S, w, d, cy] using
      (label_div_eq (A := A) (h := h) (t := u) (x := y) hh)
  have hqeq : v / P = w / P := by
    rw [← hqx, ← hqy, he]
  have hlabelx : label A h t x = (v / P) * S + cx := rfl
  have hlabely : label A h u y = (w / P) * S + cy := rfl
  have hcodeeq : cx = cy := by
    have hsum : (v / P) * S + cx = (w / P) * S + cy := by
      rw [← hlabelx, ← hlabely]
      exact he
    rw [hqeq] at hsum
    exact Nat.add_left_cancel hsum
  have hcxA : c ≤ A := posAt_le A t x hx.1.2.2.1 ht
  have hdyA : d ≤ A := posAt_le A u y hy.1.2.2.1 hu
  have hxleA : x ≤ A := by
    have := hx.1.2.2.1
    omega
  have hyleA : y ≤ A := by
    have := hy.1.2.2.1
    omega
  have hmodeq : run A c h % P = run A d h % P :=
    code_mod hcxA hdyA hcodeeq
  have hvrun : v = run A c h := by
    dsimp only [v, c]
    exact posAt_eq_run_at (A := A) (t := t) (x := x) ht h
  have hwrun : w = run A d h := by
    dsimp only [w, d]
    exact posAt_eq_run_at (A := A) (t := u) (x := y) hu h
  have hvw : v = w := by
    have hdx := Nat.div_add_mod v P
    have hdy := Nat.div_add_mod w P
    have hmodv : v % P = w % P := by
      rw [hvrun, hwrun]
      exact hmodeq
    rw [hqeq, hmodv] at hdx
    omega
  by_cases htu : t < u
  · exfalso
    have hprior : Prior t x u y := Or.inl htu
    have hmeet := meet_persists (u := t) (y := x) (t := u) (x := y)
      (A := A + h) (B := 2*u) (by omega) (by omega) (by omega) hvw
    exact hy.2.2 t x hx.1 hprior hmeet
  · by_cases hut : u < t
    · exfalso
      have hprior : Prior u y t x := Or.inl hut
      have hmeet := meet_persists (u := u) (y := y) (t := t) (x := x)
        (A := A + h) (B := 2*t) (by omega) (by omega) (by omega) hvw.symm
      exact hx.2.2 u y hy.1 hprior hmeet
    · have hteq : t = u := by omega
      subst u
      by_cases hxy : x < y
      · exfalso
        have hprior : Prior t x t y := Or.inr ⟨rfl, hxy⟩
        have hmeet := meet_persists (u := t) (y := x) (t := t) (x := y)
          (A := A + h) (B := 2*t) (by omega) (by omega) (by omega) hvw
        exact hy.2.2 t x hx.1 hprior hmeet
      · by_cases hyx : y < x
        · exfalso
          have hprior : Prior t y t x := Or.inr ⟨rfl, hyx⟩
          have hmeet := meet_persists (u := t) (y := x) (t := t) (x := y)
            (A := A + h) (B := 2*t) (by omega) (by omega) (by omega) hvw
          exact hx.2.2 t y hy.1 hprior hmeet.symm
        · exact ⟨rfl, by omega⟩

theorem capacity_height {A k : Nat}
    (ha : 2^(height k) ∣ A + height k) :
    2^k * capacity A (height k) ≤ A + height k := by
  let h := height k
  let P := 2^h
  let S := slots A h
  have hPpos : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have ha' := ha
  rcases ha with ⟨q, hq⟩
  have hqeq : (A + h) / P = q := by
    rw [hq]
    exact Nat.mul_div_cancel_left q hPpos
  have hS := slots_height (A := A) (k := k) ha'
  have hS' : 2^k * S ≤ P := hS
  have hfirst : 2^k * capacity A h = q * (2^k * S) := by
    unfold capacity
    rw [hqeq]
    dsimp only [P, S]
    rw [Nat.mul_left_comm]
  have hmain : q * (2^k * S) ≤ q * P := Nat.mul_le_mul_left q hS'
  have hfin : q * P = A + h := by
    rw [Nat.mul_comm]
    exact hq.symm
  calc
    2^k * capacity A h = q * (2^k * S) := hfirst
    _ ≤ q * P := hmain
    _ = A + h := hfin

private theorem height_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ height k := by
  cases k with
  | zero => omega
  | succ k =>
    have hp : 1 ≤ 2^(height k) := Nat.pow_pos (by decide : 0 < 2)
    simp [height]
    omega

theorem block_pack {k N : Nat} (hk : 1 ≤ k) (hn : 3*2^(height k) ≤ N) :
    ∃ (M : Nat) (f : Nat → Nat → Nat), 2^k * M ≤ 5*N ∧
      (∀ t x, N ≤ t → t < 2*N → Kept t x → f t x < M) ∧
      (∀ t x u y, N ≤ t → t < 2*N → N ≤ u → u < 2*N →
        Kept t x → Kept u y → f t x = f u y → t = u ∧ x = y) := by
  let h := height k
  let P := 2^h
  have hh : 1 ≤ h := height_pos hk
  have hPpos : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have hhP : h ≤ P := by
    dsimp only [h, P]
    exact RumorH1.MatchBounds.le_two_pow (height k)
  let U := P * (2*N / P)
  let V := U + 2*P
  let A1 := U - h
  let A2 := V - h
  let cap1 := capacity A1 h
  let cap2 := capacity A2 h
  let M := cap1 + cap2
  let f : Nat → Nat → Nat := fun t x =>
    if t + h ≤ U then label A1 h t x else cap1 + label A2 h t x
  have hdm := Nat.div_add_mod (2*N) P
  have hremlt : (2*N) % P < P := Nat.mod_lt (2*N) hPpos
  have hdmU : U + (2*N) % P = 2*N := hdm
  have hnP : 3*P ≤ N := by dsimp only [P, h]; exact hn
  have hU_le : U ≤ 2*N := by omega
  have hU_gt : 2*N - P < U := by omega
  have hU_ge_h : h ≤ U := by omega
  have hV_gt : 2*N + P < V := by dsimp only [V]; omega
  have hV_ge_h : h ≤ V := by dsimp only [V]; omega
  have hA1 : A1 + h = U := by dsimp only [A1]; omega
  have hA2 : A2 + h = V := by dsimp only [A2]; omega
  have hPU : P ∣ U := by
    refine ⟨2*N / P, ?_⟩
    dsimp only [U]
  have hPV : P ∣ V := by
    refine ⟨2*N / P + 2, ?_⟩
    dsimp only [V, U]
    rw [Nat.mul_add, Nat.mul_comm P 2]
  have hcap1 : 2^k * cap1 ≤ U := by
    have hdiv1 : 2^(height k) ∣ A1 + height k := by
      have hhdef : h = height k := rfl
      have hunfold : A1 + height k = A1 + h := by rw [hhdef]
      rw [hunfold, hA1]
      exact hPU
    have hc := capacity_height (A := A1) (k := k) hdiv1
    have hc' : 2^k * cap1 ≤ A1 + h := by
      dsimp only [cap1, h]
      exact hc
    rwa [hA1] at hc'
  have hcap2 : 2^k * cap2 ≤ V := by
    have hdiv2 : 2^(height k) ∣ A2 + height k := by
      have hhdef : h = height k := rfl
      have hunfold : A2 + height k = A2 + h := by rw [hhdef]
      rw [hunfold, hA2]
      exact hPV
    have hc := capacity_height (A := A2) (k := k) hdiv2
    have hc' : 2^k * cap2 ≤ A2 + h := by
      dsimp only [cap2, h]
      exact hc
    rwa [hA2] at hc'
  have hMbound : 2^k * M ≤ 5*N := by
    have hsum : 2^k * M = 2^k * cap1 + 2^k * cap2 := by
      dsimp only [M]
      rw [Nat.mul_add]
    have hsumLE : 2^k * cap1 + 2^k * cap2 ≤ U + V := Nat.add_le_add hcap1 hcap2
    have hUV : U + V ≤ 5*N := by
      dsimp only [V]
      omega
    omega
  refine ⟨M, f, hMbound, ?_, ?_⟩
  · intro t x htN ht2N hkep
    by_cases hgrp : t + h ≤ U
    · have hlabel := label_lt (A := A1) (h := h) (t := t) (x := x) hh
        (by rw [hA1]; exact hPU) (by dsimp only [A1]; omega) hkep
      have hltM : label A1 h t x < M := by
        dsimp only [M]
        omega
      simpa [f, hgrp] using hltM
    · have hlabel := label_lt (A := A2) (h := h) (t := t) (x := x) hh
        (by rw [hA2]; exact hPV) (by
          dsimp only [A2]
          omega) hkep
      have hltM : cap1 + label A2 h t x < M := by
        dsimp only [M]
        omega
      simpa [f, hgrp] using hltM
  · intro t x u y htN ht2N huN hu2N hkep hkepu hfeq
    by_cases hgt : t + h ≤ U
    · by_cases hgu : u + h ≤ U
      · have hlabx : label A1 h t x =
            if t + h ≤ U then label A1 h t x else cap1 + label A2 h t x := by
          rw [if_pos hgt]
        have hlaby : label A1 h u y =
            if u + h ≤ U then label A1 h u y else cap1 + label A2 h u y := by
          rw [if_pos hgu]
        have hle : label A1 h t x = label A1 h u y := by
          dsimp only [f] at hfeq
          rw [if_pos hgt, if_pos hgu] at hfeq
          exact hfeq
        exact label_inj (A := A1) (h := h) (t := t) (x := x) (u := u) (y := y)
          hh (by dsimp only [A1]; omega) (by dsimp only [A1]; omega)
          (by dsimp only [A1]; omega) (by dsimp only [A1]; omega) hkep hkepu hle
      · exfalso
        have hlabt : label A1 h t x < cap1 := label_lt (A := A1) (h := h)
          (t := t) (x := x) hh (by rw [hA1]; exact hPU)
          (by dsimp only [A1]; omega) hkep
        have hlabu : label A2 h u y < cap2 := label_lt (A := A2) (h := h)
          (t := u) (x := y) hh (by rw [hA2]; exact hPV)
          (by dsimp only [A2]; omega) hkepu
        dsimp only [f] at hfeq
        rw [if_pos hgt, if_neg hgu] at hfeq
        dsimp only [cap1, cap2, M] at hlabt hlabu hfeq
        omega
    · by_cases hgu : u + h ≤ U
      · exfalso
        have hlabt : label A1 h u y < cap1 := label_lt (A := A1) (h := h)
          (t := u) (x := y) hh (by rw [hA1]; exact hPU)
          (by dsimp only [A1]; omega) hkepu
        have hlabu : label A2 h t x < cap2 := label_lt (A := A2) (h := h)
          (t := t) (x := x) hh (by rw [hA2]; exact hPV)
          (by dsimp only [A2]; omega) hkep
        dsimp only [f] at hfeq
        rw [if_neg hgt, if_pos hgu] at hfeq
        omega
      · have hle : label A2 h t x = label A2 h u y := by
          dsimp only [f] at hfeq
          rw [if_neg hgt, if_neg hgu] at hfeq
          exact Nat.add_left_cancel hfeq
        exact label_inj (A := A2) (h := h) (t := t) (x := x) (u := u) (y := y)
          hh (by dsimp only [A2]; omega) (by dsimp only [A2]; omega)
          (by dsimp only [A2]; omega) (by dsimp only [A2]; omega) hkep hkepu hle

end RumorH1.ResiduePack
