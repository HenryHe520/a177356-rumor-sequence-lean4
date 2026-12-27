import Std

/- Exact reverse counts.  We only use m ≥ k to avoid going to negative layers. -/
namespace BackwardRead

def product (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k+1 => product f k * f k

theorem product_mono {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i ≤ g i) :
    product f k ≤ product g k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [product, product]
    exact Nat.mul_le_mul (ih (fun i a => h i (by omega))) (h k (by omega))

theorem product_eq {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i = g i) :
    product f k = product g k :=
  Nat.le_antisymm (product_mono (fun i a => Nat.le_of_eq (h i a)))
    (product_mono (fun i a => Nat.le_of_eq (h i a).symm))

private theorem four_mul (a b : Nat) : 4*(a*b) ≤ (a+b)*(a+b) := by
  have sq : ∀ x y : Nat, x ≤ y → 2*(x*y) ≤ x*x + y*y := by
    intro x y h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d x]
    omega
  have ab : 2*(a*b) ≤ a*a+b*b := by
    rcases Nat.le_total a b with h | h
    · exact sq a b h
    · rw [Nat.mul_comm a b, Nat.add_comm (a*a)]
      exact sq b a h
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a]
  omega

private theorem squared (f g : Nat → Nat) (k : Nat) :
    (2^k * product f k)*(2^k * product g k) ≤
      product (fun i => f i+g i) k * product (fun i => f i+g i) k := by
  induction k with
  | zero => simp [product]
  | succ k ih =>
    simp only [product, Nat.pow_succ]
    have h := Nat.mul_le_mul ih (four_mul (f k) (g k))
    rw [show 4*(f k*g k)=(2*f k)*(2*g k) by
      rw [Nat.mul_mul_mul_comm 2 (f k) 2 (g k)]] at h
    calc
      _ = (2^k * product f k)*(2^k * product g k)*((2*f k)*(2*g k)) := by ac_rfl
      _ ≤ _ := h
      _ = _ := by ac_rfl

theorem price (f g : Nat → Nat) (k : Nat) (h : product f k ≤ product g k) :
    2^k * product f k ≤ product (fun i => f i+g i) k := by
  have h2 := Nat.le_trans
      (Nat.mul_le_mul_left (2^k * product f k) (Nat.mul_le_mul_left (2^k) h)) (squared f g k)
  exact Nat.le_of_not_gt (fun hlt =>
    Nat.not_lt_of_ge h2 (Nat.mul_lt_mul_of_lt_of_lt hlt hlt))

def hist : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | j+1, m, r =>
    (if r%2=0 then hist j (m-1) (r/2) else 0) +
    (if (r+m)%2=0 then hist j (m-1) ((r+m)/2) else 0)

def branch (m r b j : Nat) :=
  if (r+m*b)%2=0 then hist j (m-1) ((r+m*b)/2) else 0

def score (K m r b : Nat) := product (branch m r b) K
def potential (K m r : Nat) := product (fun j => hist j m r) K
def guess (K m r : Nat) := if score K m r 0 < score K m r 1 then 1 else 0
def miss (K m r b : Nat) := if guess K m r = b then 0 else 1

theorem hist_step (j m r : Nat) : hist (j+1) m r = branch m r 0 j + branch m r 1 j := by
  simp [hist, branch]

theorem true_branch {m x r b : Nat} (he : 2*x=m*b+r) (j : Nat) :
    branch m r b j = hist j (m-1) x := by
  unfold branch
  rw [Nat.add_comm r, ← he, if_pos (by omega), show 2*x/2=x by omega]

theorem hist_bound (j m r : Nat) : hist j m r ≤ 2^j := by
  induction j generalizing m r with
  | zero => simp [hist]
  | succ j ih =>
    rw [hist, Nat.pow_succ]
    have h1 := ih (m-1) (r/2)
    have h2 := ih (m-1) ((r+m)/2)
    split <;> split <;> omega

theorem branch_sum (K m r : Nat) :
    product (fun j => branch m r 0 j + branch m r 1 j) K =
    potential K m r * hist K m r := by
  induction K with
  | zero => simp [product, potential, hist]
  | succ K ih =>
    rw [product, ih, ← hist_step]
    rfl

theorem score_price {K m r b : Nat} (hb : b ≤ 1) :
    (2^K)^miss K m r b * score K m r b ≤ potential K m r * hist K m r := by
  rw [← branch_sum]
  unfold miss
  split
  · rw [Nat.pow_zero,Nat.one_mul]
    apply product_mono
    intro j _
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> omega
  · rename_i h
    rw [Nat.pow_one]
    unfold guess at h
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · apply price
      change score K m r 0 ≤ score K m r 1
      split at h <;> omega
    · rw [show (fun j => branch m r 0 j + branch m r 1 j) =
          (fun j => branch m r 1 j + branch m r 0 j) by funext j; exact Nat.add_comm ..]
      apply price
      change score K m r 1 ≤ score K m r 0
      split at h <;> omega

theorem step_price {K m r b x : Nat} (hb : b ≤ 1) (he : 2*x=m*b+r) :
    (2^K)^miss K m r b * potential K (m-1) x ≤ potential K m r * hist K m r := by
  have p := score_price (K:=K) (m:=m) (r:=r) hb
  rw [show score K m r b = potential K (m-1) x from
    product_eq (fun i _ => true_branch he i)] at p
  exact p

/-- A path indexed by absolute layers, with no requirement on how bits are chosen. -/
def Valid (start : Nat) (z b : Nat → Nat) : Prop :=
  ∀ m, start < m → b m ≤ 1 ∧ 2*z (m-1)=m*b m+z m

theorem positive {t : Nat} {z b} (hv : Valid t z b) (m j : Nat) (hj : t+j ≤ m) :
    1 ≤ hist j m (z m) := by
  induction j generalizing m with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    obtain ⟨hb,he⟩ := hv m (by omega)
    rw [hist_step]
    have prev := ih (m-1) (by omega)
    have h := true_branch he j
    rcases (by omega : b m = 0 ∨ b m = 1) with h0|h1
    · rw [h0] at h
      omega
    · rw [h1] at h
      omega

def errors (K s : Nat) (z b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | d+1 => errors K s z b d + miss K (s+d+1) (z (s+d+1)) (b (s+d+1))

theorem telescope {t : Nat} {z b} (hv : Valid t z b) {s K : Nat} (hs : t ≤ s)
    {M : Nat} {d : Nat} (cap : ∀ m, s < m → m ≤ s+d → hist K m (z m) ≤ M) :
    (2^K)^errors K s z b d * potential K s (z s) ≤
      M^d * potential K (s+d) (z (s+d)) := by
  induction d with
  | zero => simp [errors]
  | succ d ih =>
    have hi := ih (fun m h l => cap m h (by omega))
    obtain ⟨hb,he⟩ := hv (s+d+1) (by omega)
    have hp := step_price (K:=K) hb he
    rw [Nat.add_sub_cancel] at hp
    have hp' := Nat.le_trans hp
      (Nat.mul_le_mul_left _ (cap (s+d+1) (by omega) (by omega)))
    rw [errors, Nat.pow_add, Nat.pow_succ M]
    calc
      _ = ((2^K)^errors K s z b d * potential K s (z s)) *
          (2^K)^miss K (s+d+1) (z (s+d+1)) (b (s+d+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ hi
      _ = M^d * ((2^K)^miss K (s+d+1) (z (s+d+1)) (b (s+d+1)) *
          potential K (s+d) (z (s+d))) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hp'
      _ = _ := by rw [Nat.add_succ]; ac_rfl

theorem mistake_bound {t : Nat} {z b} (hv : Valid t z b) {s K d : Nat}
    (hs : t+K ≤ s) (M : Nat → Nat)
    (cap : ∀ m, s ≤ m → m ≤ s+d → ∀ j, j ≤ K → hist j m (z m) ≤ M j) :
    2^(K*errors K s z b d) ≤ M K ^ d * product M K := by
  have lo : 1 ≤ potential K s (z s) := by
    have h : ∀ j, j ≤ K → 1 ≤ potential j s (z s) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.le_refl _
      | succ j ih =>
        intro hj
        rw [show potential (j+1) s (z s)=potential j s (z s)*hist j s (z s) by rfl]
        exact Nat.mul_pos (ih (by omega)) (positive hv s j (by omega))
    exact h K (by omega)
  have up : potential K (s+d) (z (s+d)) ≤ product M K :=
    product_mono (fun i h => cap (s+d) (by omega) (by omega) i (by omega))
  rw [Nat.pow_mul]
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ lo) (Nat.le_trans
    (telescope hv (by omega : t ≤ s) (K:=K) (d:=d) (M:=M K)
      (fun m h l => cap m (by omega) l K (by omega))) (Nat.mul_le_mul_left _ up))

private theorem branch_lift {j : Nat}
    (ih : ∀ m r a b, j ≤ m →
      hist j (m+2^j*a) (r+2^j*b) = hist j m r)
    (m r a b c : Nat) (hm : j+1 ≤ m) :
    branch (m+2^(j+1)*a) (r+2^(j+1)*b) c j = branch m r c j := by
  have es : r+2^(j+1)*b+(m+2^(j+1)*a)*c = (r+m*c)+2*(2^j*(b+a*c)) := by
    rw [Nat.add_mul m, Nat.pow_succ, Nat.mul_add (2^j)]
    rw [Nat.mul_add 2]
    ac_rfl
  unfold branch
  rw [es, show (r+m*c+2*(2^j*(b+a*c)))%2=(r+m*c)%2 by omega]
  rw [show (r+m*c+2*(2^j*(b+a*c)))/2=(r+m*c)/2+2^j*(b+a*c) by omega]
  have em : m+2^(j+1)*a-1=m-1+2^j*(2*a) := by
    rw [Nat.pow_succ,Nat.mul_assoc]; omega
  rw [em, ih (m-1) ((r+m*c)/2) (2*a) (b+a*c) (by omega)]

theorem hist_lift (j m r a b : Nat) (hm : j ≤ m) :
    hist j (m+2^j*a) (r+2^j*b) = hist j m r := by
  induction j generalizing m r a b with
  | zero => rfl
  | succ j ih =>
    rw [hist_step, hist_step j m, branch_lift ih m r a b 0 hm, branch_lift ih m r a b 1 hm]

theorem score_lift (K m r a b c : Nat) (hm : K ≤ m) :
    score K (m+2^K*a) (r+2^K*b) c = score K m r c := by
  apply product_eq
  intro i hi
  have e : 2^K=2^(i+1)*2^(K-(i+1)) := by
    rw [← Nat.pow_add,show i+1+(K-(i+1))=K by omega]
  rw [e,Nat.mul_assoc _ _ a,Nat.mul_assoc _ _ b]
  exact branch_lift (hist_lift i) m r _ _ c (by omega)

theorem guess_lift (K m r a b : Nat) (hm : K ≤ m) :
    guess K (m+2^K*a) (r+2^K*b) = guess K m r := by
  unfold guess
  rw [score_lift K m r a b 0 hm, score_lift K m r a b 1 hm]

theorem low_only (K m r : Nat) (hm : K ≤ m) :
    guess K m r = guess K (m%2^K+2^K) (r%2^K) := by
  have h : K ≤ m%2^K+2^K := by have := Nat.lt_two_pow_self (n:=K); omega
  have ha := guess_lift K m r 1 0 hm
  have hb := guess_lift K (m%2^K+2^K) (r%2^K) (m/2^K) (r/2^K) h
  have em : m%2^K+2^K+2^K*(m/2^K) = m+2^K := by
    have e := Nat.mod_add_div m (2^K)
    omega
  simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at ha
  rw [em, Nat.mod_add_div r (2^K), ha] at hb
  exact hb

end BackwardRead
