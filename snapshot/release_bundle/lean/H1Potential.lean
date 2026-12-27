import H1Branch

/-! Finite potential argument for dyadic support. All quantities are integers. -/
namespace RumorH1.Potential
open RumorH1.Missing RumorH1.WeightLoss RumorH1.Branch

def live (n : Nat) := if n = 0 then 0 else 1

def bank (m S : Nat) (X : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 2*bank m S X k + 2*tree (cap m) S X k

def account (m S : Nat) (X : List Nat) (k : Nat) := bank m S X k + min S k

theorem bank_balance (m S : Nat) (X : List Nat) (k : Nat) :
    bank m (S-1) (kid S X 0) k + bank m (S-1) (kid S X 1) k +
      2*(2^k * cap m X.length) =
    2 * bank m S X k + 2 * tree (cap m) S X k := by
  induction k with
  | zero => simp [bank,tree]
  | succ k ih =>
    simp only [bank,tree,Nat.pow_succ,Nat.mul_right_comm (2^k) 2 (cap m X.length)]
    omega

theorem bank_bound (m S : Nat) (X : List Nat) (k : Nat) :
    bank m S X k ≤ k * 2^k * X.length := by
  induction k with
  | zero => simp [bank]
  | succ k ih =>
    have h := tree_le (cap m) (fun _ => Nat.min_le_left _ _) S X k
    rw [bank,Nat.pow_succ]
    grind

theorem spend {m S v k : Nat} (hs : 1 ≤ S) (X : List Nat)
    (hk : 128*v+640 ≤ 43*k) (hm : ¬ 2^(v+1) ∣ m) :
    account m (S-1) (kid S X 0) k + account m (S-1) (kid S X 1) k +
      2 * (if X.length = m then 1 else 0) ≤ 2 * account m S X k := by
  have he := bank_balance m S X k
  have hu := cap_bound m S X k
  unfold account
  by_cases h : X.length = m
  · rw [if_pos h]
    by_cases hl : k ≤ S
    · have hd := cap_drop (X := X) hl hk hm h
      have hc : cap m X.length = m := by simp [cap,h]
      rw [hc] at he
      omega
    · omega
  · rw [if_neg h]
    omega

/-- A schedule chooses the block length used for each positive multiplicity. -/
def Schedule (K : Nat → Nat) : Prop :=
  ∀ m, 1 ≤ m → ∃ v : Nat, 128*v+640 ≤ 43*K m ∧ ¬ 2^(v+1) ∣ m

def pot (K : Nat → Nat) (S : Nat) (X : List Nat) : Nat → Nat
  | 0 => 0
  | n+1 => pot K S X n + account (n+1) S X (K (n+1))

def cost (K : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cost K n + K (n+1) * (2^(K (n+1)) + 1)

theorem pot_bound (K : Nat → Nat) (S n : Nat) :
    pot K S [0] n ≤ cost K n := by
  induction n with
  | zero => simp [cost,pot]
  | succ n ih =>
    have hb := bank_bound (n+1) S [0] (K (n+1))
    simp only [List.length_singleton,Nat.mul_one] at hb
    rw [pot,cost,account,Nat.mul_add,Nat.mul_one]
    omega

def small (n x : Nat) := if 1 ≤ x ∧ x ≤ n then 1 else 0

theorem pot_spend {K : Nat → Nat} (hw : Schedule K) {S : Nat} (hs : 1 ≤ S)
    (X : List Nat) (n : Nat) :
    pot K (S-1) (kid S X 0) n + pot K (S-1) (kid S X 1) n +
      2 * small n X.length ≤ 2 * pot K S X n := by
  induction n with
  | zero => simp only [pot,small]; split <;> omega
  | succ n ih =>
    obtain ⟨v,hv,hm⟩ := hw (n+1) (by omega)
    have he := spend hs X hv hm
    have hstep : small (n+1) X.length = small n X.length +
        (if X.length = n+1 then 1 else 0) := by
      unfold small
      split <;> split <;> split <;> omega
    rw [pot,pot,pot,hstep]
    omega

theorem support_bound (S : Nat) (X : List Nat) (h : Nat) :
    tree live S X h ≤ 2^h * live X.length := by
  by_cases he : X.length = 0
  · have hl := tree_le live (by intro a; unfold live; split <;> omega) S X h
    rw [he,Nat.mul_zero] at hl
    omega
  · rw [show live X.length = 1 by simp [live,he]]
    exact tree_const_bound live (fun _ => by unfold live; split <;> omega) _ _ _

private theorem one_level {K : Nat → Nat} (hw : Schedule K) {S : Nat} (hs : 1 ≤ S)
    (X : List Nat) (n : Nat) :
    (n+1) * (pot K (S-1) (kid S X 0) n + pot K (S-1) (kid S X 1) n) +
      2*((n+1)*live X.length) ≤
      2*X.length + 2*((n+1)*pot K S X n) := by
  have h := Nat.mul_le_mul_left (n+1) (pot_spend hw hs X n)
  have hle : (n+1)*live X.length ≤ X.length + (n+1)*small n X.length := by
    unfold live small
    split <;> split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega
  grind

theorem support_cost {K : Nat → Nat} (hw : Schedule K) (n : Nat)
    {S h : Nat} (hs : h ≤ S) (X : List Nat) :
    h*((n+1)*tree live S X h) ≤ 2^h*(h*X.length + (n+1)*pot K S X n) := by
  induction h generalizing S X with
  | zero => simp
  | succ h ih =>
    have h0 := ih (S := S-1) (by omega) (kid S X 0)
    have h1 := ih (S := S-1) (by omega) (kid S X 1)
    have hl := Nat.mul_le_mul_left (2^h) (one_level hw (by omega : 1 ≤ S) X n)
    have hb := Nat.mul_le_mul_left (n+1) (support_bound S X (h+1))
    have he := congrArg (fun a => 2^h*(h*a)) (kids S X)
    rw [tree,Nat.pow_succ] at hb ⊢
    grind

theorem finite_bound {K : Nat → Nat} (hw : Schedule K) (n : Nat)
    {S h : Nat} (hs : h ≤ S) :
    h*((n+1)*tree live S [0] h) ≤ 2^h*(h + (n+1)*cost K n) := by
  have hu := support_cost hw n hs [0]
  simp only [List.length_singleton,Nat.mul_one] at hu
  exact Nat.le_trans hu (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (pot_bound K S n)) _))

end RumorH1.Potential
