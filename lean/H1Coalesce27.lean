import Std

/-! Exact non-coalescing six-step orbits in the coset Z + 26/27 for Q = 27, T = 13. -/
namespace RumorH1.Coalesce27

def runScale (q u w : Nat) : Nat → Nat
  | 0 => w
  | k+1 => (2 * runScale q u w k) % (q * (u + k + 1))

theorem runScale_add (q u w k m : Nat) :
    runScale q u w (k+m) = runScale q (u+k) (runScale q u w k) m := by
  induction m generalizing u w with
  | zero => simp [runScale]
  | succ m ih =>
    have hk : k+(m+1) = k+m+1 := by omega
    rw [hk, runScale, ih]
    simp only [runScale]
    congr 2
    omega

theorem orbit1_six (n : Nat) :
    runScale 27 (13+6*n) (53+18*n) 6 = 53+18*(n+1) := by
  simp only [runScale]
  have e1 : (2*(53+18*n)) % (27*(13+6*n+1)) = 106+36*n := by
    have hl : 2*(53+18*n) = 106+36*n := by grind
    have hm : 27*(13+6*n+1) = 378+162*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e1]
  have e2 : (2*(106+36*n)) % (27*(13+6*n+1+1)) = 212+72*n := by
    have hl : 2*(106+36*n) = 212+72*n := by grind
    have hm : 27*(13+6*n+1+1) = 405+162*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e2]
  have e3 : (2*(212+72*n)) % (27*(13+6*n+1+1+1)) = 424+144*n := by
    have hl : 2*(212+72*n) = 424+144*n := by grind
    have hm : 27*(13+6*n+1+1+1) = 432+162*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e3]
  have e4 : (2*(424+144*n)) % (27*(13+6*n+1+1+1+1)) = 389+126*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 27*(13+6*n+1+1+1+1) ≤ 2*(424+144*n))]
    rw [show 2*(424+144*n)-27*(13+6*n+1+1+1+1) = 389+126*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e4]
  have e5 : (2*(389+126*n)) % (27*(13+6*n+1+1+1+1+1)) = 292+90*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 27*(13+6*n+1+1+1+1+1) ≤ 2*(389+126*n))]
    rw [show 2*(389+126*n)-27*(13+6*n+1+1+1+1+1) = 292+90*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e5]
  have e6 : (2*(292+90*n)) % (27*(13+6*n+1+1+1+1+1+1)) = 71+18*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 27*(13+6*n+1+1+1+1+1+1) ≤ 2*(292+90*n))]
    rw [show 2*(292+90*n)-27*(13+6*n+1+1+1+1+1+1) = 71+18*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e6]
  grind

theorem orbit1_6n (n : Nat) : runScale 27 13 53 (6*n) = 53+18*n := by
  induction n with
  | zero => simp [runScale]
  | succ n ih =>
    rw [show 6*(n+1) = 6*n+6 by omega, runScale_add, ih]
    exact orbit1_six n

theorem orbit2_six (n : Nat) :
    runScale 27 (13+6*n) (188+72*n) 6 = 188+72*(n+1) := by
  simp only [runScale]
  have e1 : (2*(188+72*n)) % (27*(13+6*n+1)) = 376+144*n := by
    have hl : 2*(188+72*n) = 376+144*n := by grind
    have hm : 27*(13+6*n+1) = 378+162*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e1]
  have e2 : (2*(376+144*n)) % (27*(13+6*n+1+1)) = 347+126*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 27*(13+6*n+1+1) ≤ 2*(376+144*n))]
    rw [show 2*(376+144*n)-27*(13+6*n+1+1) = 347+126*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e2]
  have e3 : (2*(347+126*n)) % (27*(13+6*n+1+1+1)) = 262+90*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 27*(13+6*n+1+1+1) ≤ 2*(347+126*n))]
    rw [show 2*(347+126*n)-27*(13+6*n+1+1+1) = 262+90*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e3]
  have e4 : (2*(262+90*n)) % (27*(13+6*n+1+1+1+1)) = 65+18*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 27*(13+6*n+1+1+1+1) ≤ 2*(262+90*n))]
    rw [show 2*(262+90*n)-27*(13+6*n+1+1+1+1) = 65+18*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e4]
  have e5 : (2*(65+18*n)) % (27*(13+6*n+1+1+1+1+1)) = 130+36*n := by
    have hl : 2*(65+18*n) = 130+36*n := by grind
    have hm : 27*(13+6*n+1+1+1+1+1) = 486+162*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e5]
  have e6 : (2*(130+36*n)) % (27*(13+6*n+1+1+1+1+1+1)) = 260+72*n := by
    have hl : 2*(130+36*n) = 260+72*n := by grind
    have hm : 27*(13+6*n+1+1+1+1+1+1) = 513+162*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e6]
  grind

theorem orbit2_6n (n : Nat) : runScale 27 13 188 (6*n) = 188+72*n := by
  induction n with
  | zero => simp [runScale]
  | succ n ih =>
    rw [show 6*(n+1) = 6*n+6 by omega, runScale_add, ih]
    exact orbit2_six n

theorem runScale_zero_future (q u w k m : Nat)
    (h : runScale q u w k = 0) : runScale q u w (k+m) = 0 := by
  rw [runScale_add, h]
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [runScale] at ih ⊢
    rw [ih]
    simp

theorem gap_6n (n : Nat) :
    runScale 27 13 188 (6*n) - runScale 27 13 53 (6*n) = 27*(5+2*n) := by
  rw [orbit1_6n, orbit2_6n]
  grind

theorem non_coalescing_coset_27 : ∀ k : Nat,
    runScale 27 13 53 k ≠ runScale 27 13 188 k ∧
    runScale 27 13 53 k ≠ 0 ∧ runScale 27 13 188 k ≠ 0 := by
  intro k
  let n := k / 6 + 1
  have hk6 : k ≤ 6*n := by dsimp [n]; omega
  let m := 6*n - k
  have hsum : k+m = 6*n := by dsimp [m]; omega
  have h1 := orbit1_6n n
  have h2 := orbit2_6n n
  have hgap := gap_6n n
  constructor
  · intro heq
    have hfuture : runScale 27 13 53 (6*n) = runScale 27 13 188 (6*n) := by
      rw [← hsum, runScale_add, runScale_add, heq]
    rw [h1,h2] at hfuture
    omega
  constructor
  · intro hz
    have hfuture : runScale 27 13 53 (6*n) = 0 := by
      rw [← hsum]; exact runScale_zero_future 27 13 53 k m hz
    rw [h1] at hfuture
    omega
  · intro hz
    have hfuture : runScale 27 13 188 (6*n) = 0 := by
      rw [← hsum]; exact runScale_zero_future 27 13 188 k m hz
    rw [h2] at hfuture
    omega

theorem positive_and_non_coalescing_27 : ∀ k : Nat,
    0 < runScale 27 13 53 k ∧ 0 < runScale 27 13 188 k ∧
    runScale 27 13 53 k ≠ runScale 27 13 188 k := by
  intro k
  have h := non_coalescing_coset_27 k
  omega

theorem seeds_coset : 53 % 27 = 26 ∧ 188 % 27 = 26 := by decide

end RumorH1.Coalesce27
