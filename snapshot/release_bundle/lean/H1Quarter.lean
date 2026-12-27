import H1Potential

/-! Explicit fourth-root saving for the support of the moving subset sums. -/
namespace RumorH1.Quarter
open RumorH1.Missing RumorH1.WeightLoss RumorH1.Branch RumorH1.Potential

def ord (m : Nat) : Nat :=
  if h : 0 < m ∧ m%2 = 0 then ord (m/2) + 1 else 0
termination_by m
decreasing_by exact Nat.div_lt_self h.1 (by decide)

def block (v : Nat) := (128*v+682)/43
def K (m : Nat) := block (ord m)

theorem ord_nd {m : Nat} (hm : 0 < m) : ¬ 2^(ord m+1) ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [ord]
    split
    · rename_i h
      intro hd
      have hv := ih (m/2) (Nat.div_lt_self hm (by decide)) (by omega)
      apply hv
      apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
      rw [Nat.mul_comm 2,← Nat.pow_succ,show 2*(m/2) = m by omega]
      exact hd
    · rename_i h
      intro hd
      have he : m%2 = 0 := Nat.mod_eq_zero_of_dvd hd
      omega

theorem valid_K : Schedule K := by
  intro m hm
  refine ⟨ord m,?_,ord_nd hm⟩
  unfold K block
  omega

private theorem linear_pow (a : Nat) : a+1 ≤ 2^a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ]
    omega

theorem block_bound (v : Nat) :
    block v * (2^(block v)+1) ≤ 2^24 * 2^(3*v) := by
  let a := v/43
  have hb : block v + a ≤ 3*v+15 := by unfold a block; omega
  have hl : block v ≤ 256*2^a := by
    have he : block v ≤ 256*(a+1) := by unfold block a; omega
    have h := linear_pow a
    omega
  have hh : 2^(block v)+1 ≤ 2^(block v+1) := by
    have := Nat.two_pow_pos (block v)
    rw [Nat.pow_succ]
    omega
  have hx := Nat.mul_le_mul hl hh
  rw [show 256 = (2:Nat)^8 by decide,← Nat.pow_add,← Nat.pow_add] at hx
  rw [← Nat.pow_add]
  exact Nat.le_trans hx (Nat.pow_le_pow_right (by decide) (by omega))

def energy : Nat → Nat
  | 0 => 0
  | n+1 => energy n + 2^(3*ord (n+1))

theorem cost_energy (n : Nat) : cost K n ≤ 2^24 * energy n := by
  induction n with
  | zero => simp [cost,energy]
  | succ n ih =>
    rw [cost,energy,Nat.mul_add (2^24)]
    exact Nat.add_le_add ih (block_bound (ord (n+1)))

private theorem odd_term (n : Nat) : ord (2*n+1) = 0 := by
  rw [ord]
  split <;> omega

private theorem even_term (n : Nat) :
    2^(3*ord (2*(n+1))) = 8*2^(3*ord (n+1)) := by
  have h : ord (2*(n+1)) = ord (n+1) + 1 := by
    rw [ord]
    split
    · rw [show 2*(n+1)/2 = n+1 by omega]
    · omega
  rw [h,Nat.mul_succ,Nat.add_comm (3*ord (n+1)), Nat.pow_add]

theorem energy_even (n : Nat) : energy (2*n) = 8*energy n + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := even_term n
    rw [show 2*(n+1) = 2*n+1+1 by omega] at h ⊢
    rw [energy,h,energy,odd_term,energy,ih]
    simp only [Nat.mul_zero,Nat.pow_zero]
    omega

theorem energy_cube (n : Nat) : energy n + n ≤ 2*n*n*n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n; decide
    let m := n/2
    have hm : m < n := Nat.div_lt_self (by omega) (by decide)
    have hx := ih m hm
    rcases (show n = 2*m ∨ n = 2*m+1 by unfold m; omega) with he|he
    · rw [he,energy_even]
      grind
    · rw [he,energy,odd_term,energy_even]
      simp only [Nat.mul_zero,Nat.pow_zero]
      have h1 : 0 ≤ m*m := Nat.zero_le _
      grind

theorem cost_cube (n : Nat) : cost K n ≤ 2^25*n*n*n := by
  have he := cost_energy n
  have hx := energy_cube n
  rw [show (2:Nat)^24 = 16777216 by decide] at he
  rw [show (2:Nat)^25 = 33554432 by decide]
  rw [show 33554432*n*n*n = 16777216*(2*n*n*n) by grind]
  omega

/-- At least a factor B/2 saving, using only a finite threshold. -/
theorem support_quarter {S h B : Nat} (hs : h ≤ S) (hb : 1 ≤ B)
    (hh : 2^25*B*B*B*B ≤ h) :
    B * tree live S [0] h ≤ 2*2^h := by
  let n := B-1
  have hn : n+1 = B := by unfold n; omega
  have hf := finite_bound valid_K n hs
  rw [hn] at hf
  have hc := cost_cube n
  have hg : B*cost K n ≤ h := by
    rw [Nat.mul_comm]
    apply Nat.le_trans _ hh
    have hn' : n ≤ B := by omega
    have hle := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (2^25) hn') hn') hn'
    exact Nat.mul_le_mul_right _ (Nat.le_trans hc hle)
  have hp : 0 < h := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) hb) hb) hb) hb) hh
  have hle := Nat.mul_le_mul_left (2^h) (show h+B*cost K n ≤ 2*h by omega)
  have he := Nat.le_trans hf hle
  rw [show 2^h*(2*h) = h*(2*2^h) by grind] at he
  exact Nat.le_of_mul_le_mul_left he hp

end RumorH1.Quarter
