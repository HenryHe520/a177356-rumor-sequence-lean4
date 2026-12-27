import H1WeightLoss

/-! Exact binary lifting tree. Each node carries its list of integer
offsets. Counting only, with no use of probability libraries. -/
namespace RumorH1.Branch
open RumorH1.Missing RumorH1.WeightLoss

def halve (u : Nat) : List Nat → List Nat
  | [] => []
  | a::l => if (a+u)%2 = 0 then ((a+u)/2)::halve u l else halve u l

def kid (S : Nat) (X : List Nat) (u : Nat) := halve u (doubleList X S)

def freq (S : Nat) (X : List Nat) (k r : Nat) :=
  mass (sums X (weights S k)) k r

def tree (f : Nat → Nat) (S : Nat) (X : List Nat) : Nat → Nat
  | 0 => f X.length
  | k+1 => tree f (S-1) (kid S X 0) k + tree f (S-1) (kid S X 1) k

theorem halve_len (l : List Nat) : (halve 0 l).length + (halve 1 l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [halve,List.length_cons]
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem kids (S : Nat) (X : List Nat) :
    (kid S X 0).length + (kid S X 1).length = 2*X.length := by
  unfold kid
  rw [halve_len]
  simp only [doubleList,List.length_append,List.length_map]
  omega

private theorem halve_append (u : Nat) (l h : List Nat) :
    halve u (l++h) = halve u l ++ halve u h := by
  induction l with
  | nil => simp [halve]
  | cons a l ih =>
    rw [List.cons_append,halve,halve,ih]
    split <;> rfl

private theorem halve_shift (w u : Nat) (l : List Nat) :
    halve u (l.map (· + 2*w)) = (halve u l).map (· + w) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,halve,ih]
    rw [show (a+2*w+u)%2 = (a+u)%2 by omega,
      show (a+2*w+u)/2 = (a+u)/2+w by omega]
    split <;> rfl

private theorem halve_sums (u : Nat) (l ws : List Nat) :
    halve u (sums l (ws.map (2*·))) = sums (halve u l) ws := by
  induction ws generalizing l with
  | nil => rfl
  | cons w ws ih =>
    rw [List.map_cons,sums,sums,ih]
    simp only [doubleList,halve_append,halve_shift]

private theorem halve_mass (l : List Nat) (k r u : Nat) :
    mass l (k+1) (u+2*r) = mass (halve u l) k r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [mass,halve,ih]
    by_cases h : (a+u)%2 = 0
    · rw [if_pos h,mass,show a+(u+2*r) = 2*((a+u)/2+r) by omega,
        Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_mod_mul_left]
      simp
      split <;> split <;> omega
    · rw [if_neg h]
      have hn : (a+(u+2*r))%2^(k+1) ≠ 0 := by
        intro he
        have hd := Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ k+1 by omega))
          (Nat.dvd_of_mod_eq_zero he)
        have hs : (a+(u+2*r))%2 = 0 := Nat.mod_eq_zero_of_dvd hd
        omega
      simp [hn]

theorem weights_succ (S k : Nat) :
    weights S (k+1) = S :: (weights (S-1) k).map (2*·) := by
  unfold weights
  rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.map_map]
  have he : weight S 0 = S := by simp [weight]
  rw [he]
  congr 2
  funext i
  simp only [Function.comp_apply,weight,Nat.pow_succ]
  rw [show S-i.succ = S-1-i by omega]
  grind

theorem freq_succ (S : Nat) (X : List Nat) (k u r : Nat) :
    freq S X (k+1) (u+2*r) = freq (S-1) (kid S X u) k r := by
  unfold freq kid
  rw [weights_succ,sums,halve_mass,halve_sums]


theorem tree_le (f : Nat → Nat) (hf : ∀ a, f a ≤ a) (S : Nat) (X : List Nat) (k : Nat) :
    tree f S X k ≤ 2^k*X.length := by
  induction k generalizing X S with
  | zero => simpa [tree] using hf X.length
  | succ k ih =>
    rw [tree,Nat.pow_succ,Nat.mul_assoc,← kids S X,Nat.mul_add]
    exact Nat.add_le_add (ih _ _) (ih _ _)

theorem tree_const_bound (f : Nat → Nat) {m : Nat} (hf : ∀ a, f a ≤ m)
    (S : Nat) (X : List Nat) (k : Nat) : tree f S X k ≤ 2^k*m := by
  induction k generalizing X S with
  | zero => simpa [tree] using hf X.length
  | succ k ih =>
    rw [tree,Nat.pow_succ,Nat.mul_right_comm (2^k) 2,Nat.mul_two]
    exact Nat.add_le_add (ih _ _) (ih _ _)

def cap (m n : Nat) := min n m

theorem cap_bound (m S : Nat) (X : List Nat) (k : Nat) :
    tree (cap m) S X k ≤ 2^k * cap m X.length := by
  have hl := tree_le (cap m) (fun a => Nat.min_le_left _ _) S X k
  have hu := tree_const_bound (cap m) (m := m) (fun a => Nat.min_le_right _ _) S X k
  unfold cap
  rcases Nat.le_total X.length m with h|h
  · rw [Nat.min_eq_left h]; exact hl
  · rw [Nat.min_eq_right h]; exact hu


theorem cap_eq_flat {S k m : Nat} {X : List Nat} (hx : X.length = m)
    (he : tree (cap m) S X k = 2^k*m) : ∀ r, freq S X k r = m := by
  induction k generalizing S X with
  | zero => intro r; simpa [freq,weights,sums,mass_zero]
  | succ k ih =>
    rw [tree,Nat.pow_succ,Nat.mul_right_comm (2^k) 2,Nat.mul_two] at he
    have h0 := cap_bound m (S-1) (kid S X 0) k
    have h1 := cap_bound m (S-1) (kid S X 1) k
    have u0 := tree_const_bound (cap m) (m := m) (fun _ => Nat.min_le_right _ _)
      (S-1) (kid S X 0) k
    have u1 := tree_const_bound (cap m) (m := m) (fun _ => Nat.min_le_right _ _)
      (S-1) (kid S X 1) k
    have v0 := Nat.le_of_mul_le_mul_left (show 2^k*m ≤ 2^k*cap m (kid S X 0).length
      by omega) (Nat.two_pow_pos _)
    have v1 := Nat.le_of_mul_le_mul_left (show 2^k*m ≤ 2^k*cap m (kid S X 1).length
      by omega) (Nat.two_pow_pos _)
    unfold cap at v0 v1
    have len := kids S X
    intro r
    rw [← Nat.mod_add_div r 2,freq_succ]
    rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with h|h
    · rw [h]
      exact ih (by omega) (by omega) _
    · rw [h]
      exact ih (by omega) (by omega) _

theorem cap_drop {S k m v : Nat} {X : List Nat} (hs : k ≤ S)
    (hk : 128*v+640 ≤ 43*k) (hm : ¬ 2^(v+1) ∣ m) (hx : X.length = m) :
    tree (cap m) S X k + 1 ≤ 2^k * m := by
  have hl := tree_const_bound (cap m) (m := m) (fun _ => Nat.min_le_right _ _) S X k
  apply Nat.lt_of_le_of_ne hl
  intro he
  have hn := nonflat (X := X) hs hk (by rwa [hx])
  have hf := cap_eq_flat hx he
  apply hn
  intro r
  exact (hf r).trans (hf 0).symm

end RumorH1.Branch
