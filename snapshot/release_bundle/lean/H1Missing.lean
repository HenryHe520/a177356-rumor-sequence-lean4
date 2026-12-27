import Std

/-! A dyadic histogram obstruction, with repetitions allowed in both lists.
No complex-number or polynomial factorization lemmas are used. -/
namespace RumorH1.Missing

/-- The count of x in X satisfying x+r = 0 mod 2^i. -/
def mass (X : List Nat) (i r : Nat) : Nat :=
  match X with
  | [] => 0
  | x::xs => (if (x+r) % 2^i = 0 then 1 else 0) + mass xs i r

def doubleList (X : List Nat) (w : Nat) : List Nat :=
  X ++ X.map (fun x => x+w)

def sums (X : List Nat) : List Nat → List Nat
  | [] => X
  | w::ws => sums (doubleList X w) ws

def Balanced (X : List Nat) (i : Nat) : Prop :=
  ∀ r, mass X (i+1) r = mass X (i+1) (r+2^i)

def MissingAt (ws : List Nat) (i : Nat) : Prop :=
  ∀ w ∈ ws, w % 2^(i+1) ≠ 2^i

def Flat (X : List Nat) (k : Nat) : Prop :=
  ∀ r, mass X k r = mass X k 0

theorem mass_zero (X : List Nat) (r : Nat) : mass X 0 r = X.length := by
  induction X with
  | nil => rfl
  | cons x xs ih => simp [mass,ih,Nat.add_comm,Nat.mod_one]

theorem period (X : List Nat) (i r : Nat) :
    mass X i (r+2^i) = mass X i r := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    rw [mass,mass,ih,← Nat.add_assoc x,Nat.add_mod_right]

theorem period_mul (X : List Nat) (i r u : Nat) :
    mass X i (r+u*2^i) = mass X i r := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,period,ih]

private theorem mod_split (a M : Nat) (hm : 0 < M) :
    (if a % M = 0 then 1 else 0) =
    (if a % (M*2) = 0 then 1 else 0) +
    (if (a+M) % (M*2) = 0 then 1 else 0) := by
  let r := a % (M*2)
  have h : r < M*2 := Nat.mod_lt _ (by omega)
  have h1 : a % M = r % M :=
    (Nat.mod_mod_of_dvd a (Nat.dvd_mul_right M 2)).symm
  have h2 : (a+M)%(M*2) = (r+M)%(M*2) := by
    unfold r
    rw [Nat.mod_add_mod]
  rw [h1,h2]
  change (if r % M = 0 then 1 else 0) =
    (if r = 0 then 1 else 0) + (if (r+M)%(M*2) = 0 then 1 else 0)
  by_cases he : r < M
  · rw [Nat.mod_eq_of_lt he,Nat.mod_eq_of_lt (by omega : r+M < M*2)]
    split <;> split <;> omega
  · rw [Nat.mod_eq_sub_mod (by omega : M ≤ r),Nat.mod_eq_of_lt (by omega : r-M < M),
      Nat.mod_eq_sub_mod (by omega : M*2 ≤ r+M),
      Nat.mod_eq_of_lt (by omega : r+M-M*2 < M*2)]
    split <;> split <;> split <;> omega

theorem split_mass (X : List Nat) (i r : Nat) :
    mass X i r = mass X (i+1) r + mass X (i+1) (r+2^i) := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    simp only [mass,Nat.pow_succ,← Nat.add_assoc x r]
    rw [mod_split (x+r) (2^i) (Nat.pow_pos (by decide)),ih]
    ac_rfl

private theorem mass_append (X Y : List Nat) (i r : Nat) :
    mass (X++Y) i r = mass X i r + mass Y i r := by
  induction X with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem double_mass (X : List Nat) (w i r : Nat) :
    mass (doubleList X w) i r = mass X i r + mass X i (r+w) := by
  unfold doubleList
  rw [mass_append]
  apply congrArg (mass X i r + ·)
  induction X with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,mass,ih]
    rw [show x+w+r = x+(r+w) by omega]

private theorem shift_dichotomy (i w : Nat) :
    w % 2^(i+1) ≠ 2^i →
    (2^(i+1) ∣ w) ∨ ∃ b c : Nat, 2*b*w = 2^i + c*2^(i+1) := by
  intro h
  by_cases hd : 2^i ∣ w
  · obtain ⟨q,rfl⟩ := hd
    have hq := Nat.mod_add_div q 2
    rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with he|he
    · left
      refine ⟨q/2,?_⟩
      rw [Nat.pow_succ,Nat.mul_assoc]
      exact congrArg (2^i * ·) (by omega)
    · exfalso
      apply h
      have hu : 2^i*q = 2^i + (q/2)*2^(i+1) := by
        rw [Nat.pow_succ]
        have hh : q = 1+2*(q/2) := by omega
        calc
          2^i*q = 2^i*(1+2*(q/2)) := congrArg (2^i * ·) hh
          _ = _ := by grind
      rw [hu,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt]
      rw [Nat.pow_succ]
      have : 0 < (2:Nat)^i := Nat.pow_pos (by decide)
      omega
  · right
    clear h
    induction i with
    | zero => simp at hd
    | succ i ih =>
      by_cases hl : 2^i ∣ w
      · obtain ⟨q,rfl⟩ := hl
        have hq := Nat.mod_add_div q 2
        have he : q%2 = 1 := by
          apply Classical.byContradiction
          intro hn
          apply hd
          refine ⟨q/2,?_⟩
          rw [Nat.pow_succ,Nat.mul_assoc]
          exact congrArg (2^i * ·) (by omega)
        refine ⟨1,q/2,?_⟩
        simp only [Nat.pow_succ]
        have hh : q = 1+2*(q/2) := by omega
        calc
          2*1*(2^i*q) = 2*1*(2^i*(1+2*(q/2))) := by rw [← hh]
          _ = _ := by grind
      · obtain ⟨b,c,he⟩ := ih hl
        refine ⟨2*b,c,?_⟩
        have h2 := congrArg (fun x => 2*x) he
        simp only [Nat.pow_succ] at h2 ⊢
        grind


/-- A translated copy cannot restore balance at a missing level. -/
theorem cancel_double {X : List Nat} {w i : Nat}
    (hw : w % 2^(i+1) ≠ 2^i) (hb : Balanced (doubleList X w) i) :
    Balanced X i := by
  have eq : ∀ r, mass X (i+1) r + mass X (i+1) (r+w) =
      mass X (i+1) (r+2^i) + mass X (i+1) (r+w+2^i) := by
    intro r
    have h := hb r
    rw [double_mass,double_mass,show r+2^i+w = r+w+2^i by omega] at h
    exact h
  intro r
  rcases shift_dichotomy i w hw with ⟨q,hw'⟩ | ⟨b,c,he⟩
  · have h := eq r
    rw [show r+w+2^i = r+2^i+w by omega,hw',Nat.mul_comm (2^(i+1)),
        period_mul,period_mul] at h
    omega
  · have hmove : ∀ j, mass X (i+1) r + mass X (i+1) (r+2*j*w+2^i) =
        mass X (i+1) (r+2^i) + mass X (i+1) (r+2*j*w) := by
      intro j
      induction j with
      | zero => simp [Nat.add_comm]
      | succ j ih =>
        have h1 := eq (r+2*j*w)
        have h2 := eq (r+2*j*w+w)
        rw [show r+2*j.succ*w = r+2*j*w+w+w by rw [Nat.mul_succ,Nat.add_mul]; omega]
        omega
    have h := hmove b
    rw [he,← Nat.add_assoc, show r+2^i+c*2^(i+1)+2^i =
      r+2^i+2^i+c*2^(i+1) by omega, period_mul, period_mul,
      show r+2^i+2^i = r+2^(i+1) by rw [Nat.pow_succ]; omega,period] at h
    omega

theorem cancel_sums {ws X : List Nat} {i : Nat} (hm : MissingAt ws i)
    (hb : Balanced (sums X ws) i) : Balanced X i := by
  induction ws generalizing X with
  | nil => exact hb
  | cons w ws ih =>
    have h := hm w (by simp)
    have ht : MissingAt ws i := fun u hu => hm u (by simp [hu])
    exact cancel_double h (ih ht hb)

theorem flat_down {X : List Nat} {k : Nat} (hf : Flat X (k+1)) :
    Flat X k ∧ Balanced X k := by
  constructor
  · intro r
    rw [split_mass X k r,split_mass X k 0,hf r,hf (r+2^k),hf (0+2^k)]
  · intro r
    rw [hf r,hf (r+2^k)]

theorem flat_balanced {X : List Nat} {k : Nat} (hf : Flat X k) :
    ∀ i, i < k → Balanced X i := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    obtain ⟨hf',hb⟩ := flat_down hf
    by_cases he : i = k
    · exact he.symm ▸ hb
    exact ih hf' i (by omega)

open Classical in
noncomputable def missing (ws : List Nat) : Nat → Nat
  | 0 => 0
  | i+1 => missing ws i + (if MissingAt ws i then 1 else 0)

private theorem balance_divides {X ws : List Nat} {k : Nat}
    (hb : ∀ i, i < k → MissingAt ws i → Balanced X i) :
    ∀ j, j ≤ k → ∀ r, 2^(missing ws k - missing ws j) ∣ mass X j r := by
  classical
  have mono : ∀ j, j ≤ k → missing ws j ≤ missing ws k := by
    intro j hj
    clear hb
    induction k with
    | zero => have : j = 0 := by omega
              exact this ▸ Nat.le_refl _
    | succ k ih =>
      by_cases h : j = k+1
      · exact h ▸ Nat.le_refl _
      have hs := ih (by omega)
      rw [missing]
      omega
  have aux : ∀ d j, j+d = k → ∀ r, 2^(missing ws k - missing ws j) ∣ mass X j r := by
    intro d
    induction d with
    | zero =>
      intro j hj r
      have h : j = k := by omega
      rw [h,Nat.sub_self,Nat.pow_zero]
      exact Nat.one_dvd _
    | succ d ih =>
      intro j hj r
      have hle : j+1 ≤ k := by omega
      have h1 := ih (j+1) (by omega) r
      have h2 := ih (j+1) (by omega) (r+2^j)
      rw [split_mass]
      by_cases h : MissingAt ws j
      · have hs : missing ws (j+1) = missing ws j + 1 := by simp [missing,h]
        have hh := mono (j+1) hle
        rw [← hb j hle h r,← Nat.mul_two,show missing ws k - missing ws j =
          missing ws k - missing ws (j+1) + 1 by omega,Nat.pow_succ]
        exact Nat.mul_dvd_mul h1 (Nat.dvd_refl _)
      · have hs : missing ws (j+1) = missing ws j := by simp [missing,h]
        rw [← hs]
        exact Nat.dvd_add h1 h2
  intro j hj r
  exact aux (k-j) j (by omega) r

/-- A perfectly flat histogram requires one independent factor of two
in the initial multiplicity per missing valuation. -/
theorem flat_dvd {X ws : List Nat} {k : Nat} (hf : Flat (sums X ws) k) :
    2^missing ws k ∣ X.length := by
  have hb : ∀ i, i < k → MissingAt ws i → Balanced X i :=
    fun i hi hm => cancel_sums hm (flat_balanced hf i hi)
  have h := balance_divides hb 0 (by omega) 0
  simpa [missing,mass_zero] using h

end RumorH1.Missing
