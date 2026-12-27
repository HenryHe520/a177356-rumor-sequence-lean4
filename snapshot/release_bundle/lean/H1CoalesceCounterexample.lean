import Std

/-! Exact non-coalescing dyadic-scaled periodic orbits in coset Z + 32/49. -/
namespace RumorH1.Coalesce49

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
    runScale 49 (21+6*n) (228+56*n) 6 = 228+56*(n+1) := by
  simp only [runScale]
  have e1 : (2*(228+56*n)) % (49*(21+6*n+1)) = 456+112*n := by
    have hl : (2*(228+56*n)) = 456+112*n := by grind
    have hm : 49*(21+6*n+1) = 1078+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e1]
  have e2 : (2*(456+112*n)) % (49*(21+6*n+1+1)) = 912+224*n := by
    have hl : (2*(456+112*n)) = 912+224*n := by grind
    have hm : 49*(21+6*n+1+1) = 1127+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e2]
  have e3 : (2*(912+224*n)) % (49*(21+6*n+1+1+1)) = 648+154*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 49*(21+6*n+1+1+1) ≤ 2*(912+224*n))]
    rw [show 2*(912+224*n) - 49*(21+6*n+1+1+1) = 648+154*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e3]
  have e4 : (2*(648+154*n)) % (49*(21+6*n+1+1+1+1)) = 71+14*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 49*(21+6*n+1+1+1+1) ≤ 2*(648+154*n))]
    rw [show 2*(648+154*n) - 49*(21+6*n+1+1+1+1) = 71+14*n by grind]
    rw [Nat.mod_eq_of_lt]; grind
  rw [e4]
  have e5 : (2*(71+14*n)) % (49*(21+6*n+1+1+1+1+1)) = 142+28*n := by
    have hl : (2*(71+14*n)) = 142+28*n := by grind
    have hm : 49*(21+6*n+1+1+1+1+1) = 1274+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e5]
  have e6 : (2*(142+28*n)) % (49*(21+6*n+1+1+1+1+1+1)) = 284+56*n := by
    have hl : (2*(142+28*n)) = 284+56*n := by grind
    have hm : 49*(21+6*n+1+1+1+1+1+1) = 1323+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e6]
  grind

theorem orbit1_6n (n : Nat) : runScale 49 21 228 (6*n) = 228+56*n := by
  induction n with
  | zero => simp [runScale]
  | succ n ih =>
    rw [show 6*(n+1) = 6*n+6 by omega, runScale_add, ih]
    exact orbit1_six n


theorem orbit2_six (n : Nat) :
    runScale 49 (21+6*n) (571+154*n) 6 = 571+154*(n+1) := by
  simp only [runScale]
  have e1 : (2*(571+154*n)) % (49*(21+6*n+1)) = 64+14*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 49*(21+6*n+1) ≤ 2*(571+154*n))]
    rw [show 2*(571+154*n)-49*(21+6*n+1) = 64+14*n by grind]
    rw [Nat.mod_eq_of_lt (by grind : 64+14*n < 49*(21+6*n+1))]
  rw [e1]
  have e2 : (2*(64+14*n)) % (49*(21+6*n+1+1)) = 128+28*n := by
    have hl : 2*(64+14*n)=128+28*n := by grind
    have hm : 49*(21+6*n+1+1)=1127+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e2]
  have e3 : (2*(128+28*n)) % (49*(21+6*n+1+1+1)) = 256+56*n := by
    have hl : 2*(128+28*n)=256+56*n := by grind
    have hm : 49*(21+6*n+1+1+1)=1176+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e3]
  have e4 : (2*(256+56*n)) % (49*(21+6*n+1+1+1+1)) = 512+112*n := by
    have hl : 2*(256+56*n)=512+112*n := by grind
    have hm : 49*(21+6*n+1+1+1+1)=1225+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e4]
  have e5 : (2*(512+112*n)) % (49*(21+6*n+1+1+1+1+1)) = 1024+224*n := by
    have hl : 2*(512+112*n)=1024+224*n := by grind
    have hm : 49*(21+6*n+1+1+1+1+1)=1274+294*n := by grind
    rw [Nat.mod_eq_of_lt (by rw [hl,hm]; omega)]; exact hl
  rw [e5]
  have e6 : (2*(1024+224*n)) % (49*(21+6*n+1+1+1+1+1+1)) = 725+154*n := by
    rw [Nat.mod_eq_sub_mod (by grind : 49*(21+6*n+1+1+1+1+1+1) ≤ 2*(1024+224*n))]
    rw [show 2*(1024+224*n)-49*(21+6*n+1+1+1+1+1+1) = 725+154*n by grind]
    rw [Nat.mod_eq_of_lt (by grind : 725+154*n < 49*(21+6*n+1+1+1+1+1+1))]
  rw [e6]
  grind

theorem orbit2_6n (n : Nat) : runScale 49 21 571 (6*n) = 571+154*n := by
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

theorem non_coalescing_coset_49 : ∀ k : Nat,
    runScale 49 21 228 k ≠ runScale 49 21 571 k ∧
    runScale 49 21 228 k ≠ 0 ∧ runScale 49 21 571 k ≠ 0 := by
  intro k
  let n := k / 6 + 1
  have hk6 : k ≤ 6*n := by dsimp [n]; omega
  let m := 6*n - k
  have hsum : k+m = 6*n := by dsimp [m]; omega
  have h1 := orbit1_6n n
  have h2 := orbit2_6n n
  constructor
  · intro heq
    have hfuture : runScale 49 21 228 (6*n) = runScale 49 21 571 (6*n) := by
      rw [← hsum, runScale_add, runScale_add, heq]
    rw [h1,h2] at hfuture
    omega
  constructor
  · intro hz
    have hfuture : runScale 49 21 228 (6*n) = 0 := by
      rw [← hsum]; exact runScale_zero_future 49 21 228 k m hz
    rw [h1] at hfuture
    omega
  · intro hz
    have hfuture : runScale 49 21 571 (6*n) = 0 := by
      rw [← hsum]; exact runScale_zero_future 49 21 571 k m hz
    rw [h2] at hfuture
    omega

end RumorH1.Coalesce49
