import H1Core

namespace RumorH1.Joint
open RumorH1

-- Tape indices start at 0, so position a represents the (a+1)-st step.
def price (n : Nat) (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => 2*price n f k + if f k then n+k+1 else 0

def tape (n x k : Nat) : Bool := decide (n+k+1 ≤ 2*run n x k)

private theorem bound {n x : Nat} (h : x ≤ n) (k : Nat) : run n x k ≤ n+k := by
  cases k with
  | zero => exact h
  | succ k => exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

private theorem step {n x : Nat} (h : x ≤ n) (k : Nat) :
    2*run n x k = run n x (k+1) + if tape n x k then n+k+1 else 0 := by
  have := bound h k
  rw [run]
  unfold tape
  split
  · rename_i he
    have hl := of_decide_eq_true he
    rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]
    omega
  · rename_i he
    have hl : 2*run n x k < n+k+1 := by simpa using he
    rw [Nat.mod_eq_of_lt hl]; omega

theorem price_true {n x : Nat} (h : x ≤ n) (k : Nat) :
    run n x k + price n (tape n x) k = 2^k*x := by
  induction k with
  | zero => simp [price,run]
  | succ k ih =>
    have hs := step h k
    rw [price,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc 2 (2^k) x]
    omega

/-- Arbitrary formal tapes are genuine if enough room is left at the endpoint. -/
theorem safe {n y k r : Nat} {f : Nat → Bool}
    (hw : r + price n f k = 2^k*y)
    (hs : r+2*2^k < n+k+2) :
    y < n ∧ run n y k = r := by
  induction k generalizing r with
  | zero => simp only [price, run, Nat.pow_zero, Nat.one_mul] at *; omega
  | succ k ih =>
    rw [price,Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc 2 (2^k) y] at hw
    rw [Nat.pow_succ] at hs
    have hp := Nat.two_pow_pos k
    let v := 2^k*y - price n f k
    have hv : 2*v = r + if f k then n+k+1 else 0 := by unfold v; omega
    have hv' : v + price n f k = 2^k*y := by unfold v; omega
    have ht : v+2*2^k < n+k+2 := by split at hv <;> omega
    obtain ⟨ha,hb⟩ := ih hv' ht
    refine ⟨ha, ?_⟩
    rw [run,hb,hv]
    split
    · exact add_mod_eq_of_lt (by omega)
    · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

theorem safe_last_zero {n y k r : Nat} {f : Nat → Bool}
    (hw : r + price n f (k+1) = 2^(k+1)*y)
    (hl : f k = false) (ht : r < n+k+1)
    (hg : 2*2^(k+1) ≤ n+k+1) :
    y < n ∧ run n y (k+1) = r := by
  rw [price,hl,if_neg (by decide : ¬false = true), Nat.pow_succ,
      Nat.mul_comm (2^k) 2,Nat.mul_assoc 2 (2^k) y] at hw
  rw [Nat.pow_succ] at hg
  obtain ⟨ha,hb⟩ := safe (n := n) (y := y) (k := k) (r := r/2) (f := f)
    (by omega) (by omega)
  refine ⟨ha, ?_⟩
  rw [run,hb,Nat.mod_eq_of_lt (by omega)]
  omega

def flip (f : Nat → Bool) (a j : Nat) : Bool := if j = a then !f j else f j

def plus (f : Nat → Bool) (a u : Nat) := if f a then 0 else u
def minus (f : Nat → Bool) (a u : Nat) := if f a then u else 0

private theorem flip_before {f : Nat → Bool} {n a k : Nat} (hk : k ≤ a) :
    price n (flip f a) k = price n f k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [price,price,ih (by omega)]
    simp [flip,show k ≠ a by omega]

private theorem flip_price {f : Nat → Bool} {n a k u : Nat}
    (ha : n+a+1 = 2^a*u) (hk : a ≤ k) :
    price n (flip f a) (k+1) + 2^k*minus f a u =
    price n f (k+1) + 2^k*plus f a u := by
  induction k with
  | zero =>
    have he : a = 0 := by omega
    subst a
    cases h : f 0 <;> simp [flip,price,minus,plus,h] at * <;> omega
  | succ k ih =>
    by_cases he : a = k+1
    · subst a
      conv => rhs; rw [price]
      rw [price, flip_before (Nat.le_refl _)]
      cases h : f (k+1) <;> simp [flip,minus,plus,h] <;> omega
    · have hh := ih (by omega)
      have hb : flip f a (k+1) = f (k+1) := by simp [flip,Ne.symm he]
      conv => rhs; rw [price]
      rw [price,hb,Nat.pow_succ,Nat.mul_comm (2^k) 2,
          Nat.mul_assoc 2 (2^k) (minus f a u), Nat.mul_assoc 2 (2^k) (plus f a u)]
      omega

def color (f : Nat → Bool) (a u : Nat) := (plus f a u + 3*minus f a u)%4

private theorem odd_color {f : Nat → Bool} {a u : Nat} (h : u%2=1) :
    color f a u = 1 ∨ color f a u = 3 := by
  unfold color plus minus
  split <;> omega

/-- Two switches with the same signed odd residue produce an even formal seed. -/
theorem switch_pair {n x a b u v : Nat} (hx : x ≤ n) (ho : x%2=1)
    (hab : a < b) (ha : n+a+1 = 2^a*u) (hb : n+b+1 = 2^b*v)
    (hu : u%2 = 1) (hc : color (tape n x) a u = color (tape n x) b v) :
    ∃ y, y%2=0 ∧ run n x (b+1) + price n (flip (flip (tape n x) a) b) (b+1)
       = 2^(b+1)*y := by
  let f := tape n x
  let p := price n (flip (flip f a) b) (b+1)
  let A := 2*x + plus f a u + plus f b v
  let D := minus f a u + minus f b v
  have h1 := flip_price (f := f) ha (show a ≤ b by omega)
  have h2 := flip_price (f := flip f a) hb (Nat.le_refl b)
  have h3 := price_true hx (b+1)
  have ha' : plus (flip f a) b v = plus f b v := by simp [plus,flip,show b ≠ a by omega]
  have hd' : minus (flip f a) b v = minus f b v := by simp [minus,flip,show b ≠ a by omega]
  rw [ha',hd'] at h2
  change run n x (b+1) + price n f (b+1) = _ at h3
  rw [Nat.pow_succ, Nat.mul_assoc] at h3
  have eq : run n x (b+1) + p + 2^b*D = 2^b*A := by
    unfold p D A
    simp only [Nat.mul_add]
    omega
  have hp := Nat.two_pow_pos b
  have le : D ≤ A := Nat.le_of_mul_le_mul_left (show 2^b*D ≤ 2^b*A by omega) hp
  have hh : (A-D)%4 = 0 := by
    have hh := odd_color (f := f) (a := a) hu
    change color f a u = color f b v at hc
    unfold color at hc hh
    unfold A D at *
    omega
  refine ⟨(A-D)/2,by omega,?_⟩
  change run n x (b+1) + p = _
  rw [Nat.pow_succ, Nat.mul_assoc, show 2*((A-D)/2) = A-D by omega,Nat.mul_sub]
  omega

private theorem large_before {n d k : Nat} (hd : 2*2^(d+1) ≤ n+d+1)
    (hk : k ≤ d) : 2*2^(k+1) ≤ n+k+1 := by
  induction d with
  | zero => have h : k = 0 := by omega
            subst k; exact hd
  | succ d ih =>
    by_cases h : k = d+1
    · subst k; exact hd
    rw [Nat.pow_succ] at hd
    exact ih (by omega) (by omega)

private theorem spread {n x b k : Nat} (hx : x ≤ n)
    (h : n+b+2 ≤ run n x b + 2*2^b) (hk : b ≤ k) :
    n+k+2 ≤ run n x k + 2*2^k := by
  induction k with
  | zero => have he : b = 0 := by omega
            subst b; exact h
  | succ k ih =>
    by_cases h' : b = k+1
    · subst b; exact h
    have ha := ih (by omega)
    have hs := step hx k
    rw [Nat.pow_succ]
    split at hs <;> omega

/-- If the pair misses, its later position is a zero followed by only ones. -/
theorem last_zero {n x a b d u v : Nat} (hx : x ≤ n) (ho : x%2=1)
    (hab : a < b) (hbd : b ≤ d)
    (ha : n+a+1 = 2^a*u) (hb : n+b+1 = 2^b*v)
    (hu : u%2 = 1) (hc : color (tape n x) a u = color (tape n x) b v)
    (hd : 2*2^(d+1) ≤ n+d+1) (hm : ¬ Eset n (d+1) (run n x (d+1))) :
    tape n x b = false ∧ ∀ k, b < k → k ≤ d → tape n x k = true := by
  obtain ⟨y, he, hw⟩ := switch_pair hx ho hab ha hb hu hc
  have miss : ¬ (y < n ∧ run n y (b+1) = run n x (b+1)) := by
    rintro ⟨hy,hy'⟩
    have hh := tail_eq n y x (b+1) hy' (d-b)
    rw [show b+1+(d-b) = d+1 by omega] at hh
    exact hm ⟨y,hy,he,hh⟩
  constructor
  · cases hf : tape n x b with
    | false => rfl
    | true =>
      have hl : flip (flip (tape n x) a) b b = false := by
        simp [flip,show b ≠ a by omega,hf]
      have ht : run n x (b+1) < n+b+1 := Nat.mod_lt _ (by omega)
      exact False.elim (miss (safe_last_zero hw hl ht (large_before hd hbd)))
  · intro k hbk hkd
    have high : n+(b+1)+2 ≤ run n x (b+1) + 2*2^(b+1) :=
      Nat.le_of_not_lt (fun h => miss (safe hw h))
    have hk := spread hx high (k := k) hbk
    have hg := large_before hd hkd
    rw [Nat.pow_succ] at hg
    unfold tape
    exact decide_eq_true (by omega)

private theorem clash {n x a b c d j u v w z : Nat}
    (hx : x ≤ n) (ho : x%2=1)
    (hab : a < b) (hbc : b < c) (hjc : j < c) (hcd : c ≤ d)
    (ha : n+a+1 = 2^a*u) (hb : n+b+1 = 2^b*v)
    (hj : n+j+1 = 2^j*w) (hc : n+c+1 = 2^c*z)
    (hu : u%2 = 1) (hw : w%2 = 1)
    (h1 : color (tape n x) a u = color (tape n x) b v)
    (h2 : color (tape n x) j w = color (tape n x) c z)
    (hd : 2*2^(d+1) ≤ n+d+1) (hm : ¬ Eset n (d+1) (run n x (d+1))) :
    False := by
  have he := (last_zero hx ho hab (by omega) ha hb hu h1 hd hm).2 c hbc hcd
  have hf := (last_zero hx ho hjc hcd hj hc hw h2 hd hm).1
  simp [he] at hf

theorem four_half {n a b c d u v w z : Nat} (hn : n%2=0) (h4 : 4 ≤ n)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : n+a+1 = 2^a*u) (hb : n+b+1 = 2^b*v)
    (hc : n+c+1 = 2^c*w) (hd : n+d+1 = 2^d*z)
    (hu : u%2 = 1) (hv : v%2 = 1) (hw : w%2 = 1) (hz : z%2 = 1)
    (hg : 2*2^(d+1) ≤ n+d+1) :
    MLe n (d+1) := by
  intro x hx
  rcases hx with ⟨hx,ho⟩|he
  · have hxl : x ≤ n := by omega
    suffices Eset n (d+1) (run n x (d+1)) by
      obtain ⟨y,hy,hye,hh⟩ := this
      exact ⟨y,⟨hy,Or.inr (Or.inl hye)⟩,hh.symm⟩
    apply Classical.byContradiction
    intro hm
    let f := tape n x
    have h1 := odd_color (f := f) (a := a) hu
    have h2 := odd_color (f := f) (a := b) hv
    have h3 := odd_color (f := f) (a := c) hw
    have h5 := odd_color (f := f) (a := d) hz
    by_cases h12 : color f a u = color f b v
    · by_cases h13 : color f a u = color f c w
      · exact clash hxl ho hab hbc (by omega) (by omega) ha hb ha hc hu hu h12 h13 hg hm
      · by_cases h14 : color f a u = color f d z
        · exact clash hxl ho hab (by omega) (by omega) (Nat.le_refl d)
            ha hb ha hd hu hu h12 h14 hg hm
        · have h34 : color f c w = color f d z := by omega
          exact clash hxl ho hab (by omega) hcd (Nat.le_refl d) ha hb hc hd hu hw h12 h34 hg hm
    · have hc3 : color f a u = color f c w ∨ color f b v = color f c w := by omega
      have hc4 : color f a u = color f d z ∨ color f b v = color f d z := by omega
      rcases hc3 with e|e <;> rcases hc4 with g|g
      · exact clash hxl ho (by omega) hcd (by omega) (Nat.le_refl d) ha hc ha hd hu hu e g hg hm
      · exact clash hxl ho (by omega) hcd (by omega) (Nat.le_refl d) ha hc hb hd hu hv e g hg hm
      · exact clash hxl ho hbc hcd (by omega) (Nat.le_refl d) hb hc ha hd hv hu e g hg hm
      · exact clash hxl ho hbc hcd (by omega) (Nat.le_refl d) hb hc hb hd hv hv e g hg hm
  · subst x
    obtain ⟨ha',hb'⟩ := boundary_merge_two hn h4
    have hh := tail_eq _ _ _ _ hb' (d-1)
    rw [show 2+(d-1) = d+1 by omega] at hh
    exact ⟨_,⟨ha',Or.inl rfl⟩,hh⟩

end RumorH1.Joint
#print axioms RumorH1.Joint.four_half
