import Std

/- Binary integer paths through an exact power of two.
   The state with index 0 is on layer M. Digit i leads to layer M+i+1. -/
namespace PowerWindow

def code (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * code b n + b n

def weight (b : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * weight b n + (n+1) * b n

structure Path (M n : Nat) (x b : Nat → Nat) : Prop where
  even : ∃ q, x 0 = 2 * q
  inside : ∀ i ≤ n, 0 < x i ∧ x i ≤ M + i + 1
  bit : ∀ i < n, b i ≤ 1
  step : ∀ i < n, 2 * x i = x (i+1) + (M+i+1)*b i

theorem path_sum {M n} {x b} (p : Path M n x b) (j : Nat) (hj : j ≤ n) :
    2^j * x 0 = M * code b j + weight b j + x j := by
  induction j with
  | zero => simp [code,weight]
  | succ j ih =>
    have he := p.step j hj
    rw [show M+j+1=M+(j+1) by omega, Nat.add_mul] at he
    rw [Nat.pow_succ, Nat.mul_comm (2^j), Nat.mul_assoc, ih (by omega),
        code, weight, Nat.mul_add M, Nat.mul_left_comm M 2]
    omega

theorem weight_le {M n} {x b} (p : Path M n x b) (j : Nat) (hj : j ≤ n) :
    weight b j + j + 2 ≤ 2^(j+1) := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    have he := Nat.mul_le_mul_left (j+1) (p.bit j hj)
    have hh := ih (by omega)
    rw [weight,Nat.pow_succ _ (j+1)]
    omega

theorem readout {k M n : Nat} {x b} (hp : M = 2^(k+1)) (hk : k ≤ n)
    (p : Path M n x b) :
    x 0 = 2 * (code b k + 1) ∧ weight b k + x k = M := by
  obtain ⟨q,hq⟩ := p.even
  have h := path_sum p k hk
  rw [hq, ← Nat.mul_assoc, ← Nat.pow_succ, ← hp] at h
  have hw := weight_le p k hk
  rw [← hp] at hw
  obtain ⟨hx,hx'⟩ := p.inside k hk
  have hqq : q = code b k + 1 := by
    by_cases a : q ≤ code b k
    · have ha := Nat.mul_le_mul_left M a
      omega
    by_cases c : code b k + 2 ≤ q
    · have hc := Nat.mul_le_mul_left M c
      rw [Nat.mul_add] at hc
      omega
    omega
  rw [hqq,Nat.mul_add] at h
  omega

theorem partition_code {b d f : Nat → Nat} (k : Nat)
    (h : ∀ i < k, b i + d i + f i = 1) :
    code b k + code d k + code f k + 1 = 2^k := by
  induction k with
  | zero => simp [code]
  | succ k ih =>
    have hp := ih (fun i hi => h i (by omega))
    have he := h k (by omega)
    rw [code,code,code,Nat.pow_succ]
    omega

theorem no_three {k M n : Nat} {x y z b d f} (hp : M = 2^(k+1)) (hk : k ≤ n)
    (p : Path M n x b) (q : Path M n y d) (r : Path M n z f)
    (hs : x 0 + y 0 + z 0 = M+2)
    (h : ∀ i < k, b i + d i + f i = 1) : False := by
  have h₁ := (readout hp hk p).1
  have h₂ := (readout hp hk q).1
  have h₃ := (readout hp hk r).1
  have he := partition_code k h
  rw [Nat.pow_succ] at hp
  omega

theorem weight_pair {b d : Nat → Nat} (k : Nat)
    (h : ∀ i < k, b i + d i ≤ 1) :
    weight b k + weight d k + k + 2 = 2^(k+1) ∨
    weight b k + weight d k + 2*k + 2 ≤ 2^(k+1) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have hp := ih (fun i hi => h i (by omega))
    have he := h k (by omega)
    rw [weight,weight,Nat.pow_succ _ (k+1)]
    by_cases a : b k + d k = 0
    · rw [show b k = 0 by omega, show d k = 0 by omega]
      omega
    have hh := congrArg (fun x => (k+1)*x) (show b k + d k = 1 by omega)
    rw [Nat.mul_add] at hh
    by_cases h0 : k = 0
    · subst k
      simp [weight] at *
      omega
    omega

theorem grow {M n : Nat} {x y b d} (p : Path M n x b) (q : Path M n y d)
    (h : ∀ i < n, b i + d i ≤ 1) (k l : Nat) (hk : k + l ≤ n)
    (ha : M + k + 2 + k ≤ x k + y k) :
    M + (k+l) + 2 + 2^l * k ≤ x (k+l) + y (k+l) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    have hv := ih (by omega)
    have hx := p.step (k+l) (by omega)
    have hy := q.step (k+l) (by omega)
    have he := Nat.mul_le_mul_left (M+(k+l)+1) (h (k+l) (by omega))
    rw [Nat.mul_add] at he
    rw [Nat.add_assoc k l 1] at hx hy
    rw [Nat.pow_succ,Nat.mul_comm (2^l),Nat.mul_assoc]
    omega

theorem meet_ones {k l M : Nat} {x y b d} (hp : M = 2^(k+1))
    (p : Path M (k+l) x b) (q : Path M (k+l) y d)
    (hl : M + k + l < 2^l * k) :
    x k + y k = M + k + 2 ∨ ∃ i < k+l, b i = 1 ∧ d i = 1 := by
  by_cases he : ∃ i < k+l, b i = 1 ∧ d i = 1
  · exact Or.inr he
  have h : ∀ i < k+l, b i + d i ≤ 1 := by
    intro i hi
    have hb := p.bit i hi
    have hd := q.bit i hi
    by_cases u : b i = 1 ∧ d i = 1
    · exact False.elim (he ⟨i,hi,u⟩)
    omega
  have h₁ := (readout hp (by omega) p).2
  have h₂ := (readout hp (by omega) q).2
  rcases weight_pair k (fun i hi => h i (by omega)) with hfull|hsmall
  · left; omega
  · have hh := grow p q h k l (by omega) (by omega)
    have hx := p.inside (k+l) (by omega)
    have hy := q.inside (k+l) (by omega)
    omega

def opp (M : Nat) (x : Nat → Nat) (i : Nat) := M + i + 2 - x i
def flip (b : Nat → Nat) (i : Nat) := 1 - b i

theorem mirror_even {M n w : Nat} {x b} (hp : M = 2*w) (p : Path M n x b) :
    Path M n (opp M x) (flip b) := by
  constructor
  · obtain ⟨v,hv⟩ := p.even
    have hx := p.inside 0 (by omega)
    exact ⟨w+1-v,by unfold opp; omega⟩
  · intro i hi
    have hx := p.inside i hi
    unfold opp
    omega
  · intro i hi
    unfold flip
    omega
  · intro i hi
    have hx := p.inside i (by omega)
    have hy := p.inside (i+1) (by omega)
    have he := p.step i hi
    have hb := p.bit i hi
    have hm := Nat.mul_le_mul_left (M+i+1) hb
    unfold opp flip
    rw [Nat.mul_sub (M+i+1) 1 (b i)]
    omega

theorem mirror {M n k : Nat} {x b} (hp : M = 2^(k+1)) (p : Path M n x b) :
    Path M n (opp M x) (flip b) := by
  rw [Nat.pow_succ,Nat.mul_comm] at hp
  exact mirror_even hp p

/- A positive even state at a multiple of 2^(j+1) misses both edges
   at time j. The low bound does not need positivity at the end. -/
theorem lower_multiple {M j : Nat} {x b : Nat → Nat}
    (hm : 2^(j+1) ∣ M) (he : ∃ q, x 0 = 2*q) (hx : 0 < x 0)
    (hs : 2^j * x 0 = M * code b j + weight b j + x j)
    (hw : weight b j + j + 2 ≤ 2^(j+1)) : j + 2 ≤ x j := by
  have hc : code b j ≤ weight b j := by
    clear hm hs hw
    induction j with
    | zero => simp [code,weight]
    | succ j ih =>
      rw [code,weight]
      have hmul := Nat.mul_le_mul_right (b j) (show 1 ≤ j+1 by omega)
      omega
  obtain ⟨q,hq⟩ := he
  rw [hq, ← Nat.mul_assoc, ← Nat.pow_succ] at hs
  have hd : 2^(j+1) ∣ weight b j + x j := by
    have hsum : 2^(j+1) ∣ M * code b j + (weight b j + x j) := by
      rw [← Nat.add_assoc,← hs]
      exact Nat.dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hm (code b j))).mpr hsum
  have hpos : 0 < weight b j + x j := by
    by_cases ht : 0 < weight b j
    · omega
    have hz : code b j = 0 := by omega
    rw [hz,Nat.mul_zero,Nat.zero_add] at hs
    have hu := Nat.mul_pos (Nat.pow_pos (n:=j+1) (show 0 < 2 by omega)) (show 0 < q by omega)
    rw [← hs]
    exact hu
  have hh := Nat.le_of_dvd hpos hd
  omega

theorem inside_multiple {M j : Nat} {x b} (p : Path M j x b)
    (hm : 2^(j+1) ∣ M) : j + 2 ≤ x j ∧ x j ≤ M := by
  have hl := lower_multiple hm p.even (p.inside 0 (by omega)).1
    (path_sum p j (by omega)) (weight_le p j (by omega))
  have hem : 2 ∣ M := Nat.dvd_trans (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _) hm
  obtain ⟨w,hw⟩ := hem
  have pp : Path M j (opp M x) (flip b) := by
    apply mirror_even hw p
  have hr := lower_multiple hm pp.even (pp.inside 0 (by omega)).1
    (path_sum pp j (by omega)) (weight_le pp j (by omega))
  unfold opp at hr
  omega

theorem all_pairs {k l M : Nat} {x y b d} (hp : M = 2^(k+1))
    (p : Path M (k+l) x b) (q : Path M (k+l) y d)
    (hl : M + k + l < 2^l * k)
    (hne : x k ≠ y k) (hopp : x k + y k ≠ M + k + 2)
    (e f : Nat) (he : e ≤ 1) (hf : f ≤ 1) :
    ∃ i < k+l, b i = e ∧ d i = f := by
  have hx := p.inside k (by omega)
  have hy := q.inside k (by omega)
  rcases meet_ones hp p q hl with a | ⟨i₁,h₁,b₁,d₁⟩
  · contradiction
  rcases meet_ones hp p (mirror hp q) hl with a | ⟨i₂,h₂,b₂,d₂⟩
  · unfold opp at a; omega
  rcases meet_ones hp (mirror hp p) q hl with a | ⟨i₃,h₃,b₃,d₃⟩
  · unfold opp at a; omega
  rcases meet_ones hp (mirror hp p) (mirror hp q) hl with a | ⟨i₄,h₄,b₄,d₄⟩
  · unfold opp at a; omega
  unfold flip at d₂ b₃ b₄ d₄
  by_cases u : e = 1
  · by_cases v : f = 1
    · exact ⟨i₁,h₁,by omega⟩
    · exact ⟨i₂,h₂,by omega⟩
  · by_cases v : f = 1
    · exact ⟨i₃,h₃,by omega⟩
    · exact ⟨i₄,h₄,by omega⟩

#print axioms path_sum
#print axioms weight_le
#print axioms readout
#print axioms no_three
#print axioms weight_pair
#print axioms grow
#print axioms meet_ones
#print axioms mirror_even
#print axioms lower_multiple
#print axioms inside_multiple
#print axioms mirror
#print axioms all_pairs

end PowerWindow
