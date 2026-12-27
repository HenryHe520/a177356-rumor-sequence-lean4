import H1Core

namespace RumorH1.Barrier
open RumorH1

private theorem cases_step {n x : Nat} (hx : x ≤ n) (k : Nat) :
    2*run n x k = run n x (k+1) ∨
    2*run n x k = run n x (k+1)+(n+k+1) := by
  have h : run n x k ≤ n+k := by
    cases k with
    | zero => exact hx
    | succ k => exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
  rw [run]
  by_cases he : 2*run n x k < n+k+1
  · left; rw [Nat.mod_eq_of_lt he]
  · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The displacement left after centering the moduli at n+2 has width
exactly 2^k-k for k positive. -/
theorem centered {n x : Nat} (hx : x ≤ n) (k : Nat) :
    ∃ c e : Nat, k+1 ≤ e ∧ e ≤ 2^(k+1) ∧
      run n x (k+1) + (n+2)*c + 2^k = 2^(k+1)*x + e := by
  induction k with
  | zero =>
    rcases cases_step hx 0 with h|h
    · exact ⟨0,1,by decide,by decide,by simp only [run.eq_1,Nat.mul_zero,Nat.reducePow,Nat.reduceAdd] at *;omega⟩
    · exact ⟨1,2,by decide,by decide,by simp only [run.eq_1,Nat.mul_one,Nat.reducePow,Nat.reduceAdd] at *;omega⟩
  | succ k ih =>
    obtain ⟨c,e,he,hu,ha⟩ := ih
    rw [show 2^(k+1+1) = 2*2^(k+1) by rw [Nat.pow_succ,Nat.mul_comm],
        Nat.mul_assoc 2 (2^(k+1)) x]
    have hp : 2^(k+1) = 2^k*2 := Nat.pow_succ _ _
    rcases cases_step hx (k+1) with h|h
    · refine ⟨c+c,e+e,by omega,by omega,?_⟩
      rw [Nat.mul_add];omega
    · refine ⟨c+c+1,e+e-k,by omega,by omega,?_⟩
      rw [Nat.mul_add,Nat.mul_add,Nat.mul_one];omega

/-- Nearby endpoints determine the starting residue modulo any q for which
q*2^h divides n+2. This includes exact collisions. -/
theorem close_mod {n x y h q : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (hh : 1 ≤ h) (hd : 2^h*q ∣ n+2)
    (h1 : run n x h < run n y h + h) (h2 : run n y h < run n x h + h) :
    x%q = y%q := by
  cases h with
  | zero => omega
  | succ k =>
    obtain ⟨a,e,he,hu,ha⟩ := centered hx k
    obtain ⟨b,f,hf,hv,hb⟩ := centered hy k
    obtain ⟨u,hu'⟩ := hd
    rw [hu',Nat.mul_assoc,Nat.mul_assoc] at ha hb
    let A := q*(u*a)
    let B := q*(u*b)
    have hA : run n x (k+1)+2^(k+1)*A+2^k = 2^(k+1)*x+e := ha
    have hB : run n y (k+1)+2^(k+1)*B+2^k = 2^(k+1)*y+f := hb
    have hc : x+B = y+A := by
      rcases Nat.lt_trichotomy (x+B) (y+A) with ht|ht|ht
      · have h := Nat.mul_le_mul_left (2^(k+1)) (show x+B+1 ≤ y+A by omega)
        simp only [Nat.mul_add,Nat.mul_one] at h
        omega
      · exact ht
      · have h := Nat.mul_le_mul_left (2^(k+1)) (show y+A+1 ≤ x+B by omega)
        simp only [Nat.mul_add,Nat.mul_one] at h
        omega
    unfold A B at hc
    have hc' := congrArg (fun z => z%q) hc
    simpa only [Nat.add_mul_mod_self_left] using hc'

theorem separate {n x y h : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (hh : 1 ≤ h) (hd : 2^(h+1) ∣ n+2) (hp : x%2 ≠ y%2) :
    run n x h + h ≤ run n y h ∨ run n y h + h ≤ run n x h := by
  rw [Nat.pow_succ] at hd
  apply Classical.byContradiction
  intro h
  exact hp (close_mod hx hy hh hd (by omega) (by omega))

theorem no_merge {n h : Nat} (hn : 2 ≤ n) (hh : 1 ≤ h) (hd : 2^(h+1) ∣ n+2) :
    ¬ MLe n h := by
  intro hm
  obtain ⟨y,hy,he,hv⟩ :=
    ((Aset_eq_Eset_iff_MLe n h).mpr hm (run n 1 h)).mp ⟨1,by omega,rfl⟩
  have hh' := separate (by omega : 1 ≤ n) (by omega : y ≤ n) hh hd (by omega)
  omega

private theorem witness {n x y k : Nat} (hn : 2^(k+2) = n+2)
    (hx : 2*x = n) (hy : 2*y = n+2) (l : Nat) (hl : l ≤ k) :
    run n x (l+1) + 3*2^l = n+(l+1)+2 ∧ run n y (l+1) = 2^l := by
  induction l with
  | zero =>
    have hp := Nat.two_pow_pos k
    rw [Nat.pow_succ,Nat.pow_succ] at hn
    constructor <;> rw [run] <;> simp only [run.eq_1,Nat.pow_zero]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  | succ l ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    have hp := Nat.two_pow_pos l
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    rw [Nat.pow_succ] at he
    rw [Nat.pow_succ,Nat.pow_succ] at hn
    constructor
    · rw [run,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),Nat.pow_succ]
      omega
    · rw [run,hb,Nat.mod_eq_of_lt (by omega),Nat.pow_succ]
      omega

/-- Sharpness on adjacent inputs of opposite parity. -/
theorem attain {n k : Nat} (hk : 1 ≤ k) (hn : 2^(k+2) = n+2) :
    ∃ x y, x+1=y ∧ y<n ∧ x%2=1 ∧ y%2=0 ∧
      run n x (k+1) = run n y (k+1) + (k+1) := by
  have hh := hn
  rw [Nat.pow_succ,Nat.pow_succ] at hh
  have hp : k < 2^k := Nat.lt_two_pow_self
  refine ⟨n/2,n/2+1,rfl,by omega,by omega,by omega,?_⟩
  obtain ⟨ha,hb⟩ := witness (x := n/2) (y := n/2+1) hn
    (by omega) (by omega) k (Nat.le_refl _)
  omega

theorem barrier_family {n t : Nat} (ht : 3 ≤ t) (hn : n+2=2^t) :
    (∀ i, 1 ≤ i → ∀ q, q%2=1 → n+i ≠ 2^i*q) ∧
    (∀ h, 1 ≤ h → h < t → ¬ MLe n h) := by
  have h8 := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hn2 : 2 ≤ n := by simp at h8; omega
  constructor
  · intro i hi q hq he
    by_cases h : i ≤ t
    · have hd := Nat.pow_dvd_pow 2 h
      rw [← hn] at hd
      by_cases hi2 : i = 1
      · subst i
        have ht' : 2 ∣ n+2 := by simpa using hd
        simp at he
        omega
      have hsub := Nat.dvd_sub (show 2^i ∣ n+i from ⟨q,he⟩) hd
      by_cases h2 : i = 2
      · subst i
        have h8' : 8 ∣ n+2 := by rw [hn]; exact Nat.pow_dvd_pow 2 ht
        simp at he
        omega
      have hu := Nat.le_of_dvd (show 0 < n+i-(n+2) by omega) hsub
      have hl : i < 2^i := Nat.lt_two_pow_self
      omega
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ i-1 by omega)
      have hu : i-1 < 2^(i-1) := Nat.lt_two_pow_self
      have hm := Nat.mul_le_mul_left (2^i) (show 1 ≤ q by omega)
      rw [← he, Nat.mul_one] at hm
      have heq : 2^i = 2^(i-1)*2 := by rw [← Nat.pow_succ,show (i-1).succ=i by omega]
      omega
  · intro h hh hl
    apply no_merge hn2 hh
    rw [hn]
    exact Nat.pow_dvd_pow 2 hl

/-- At layer 2^t-2 the t-th and (t+1)-st quotient bits remember seed parity. -/
theorem parity_code {n x k : Nat} (hk : 1 ≤ k) (he : n+2 = 2^(k+2)) (hx : x ≤ n) :
    (x%2=0 ↔ ((n+(k+1)+1 ≤ 2*run n x (k+1)) ↔
                (n+(k+2)+1 ≤ 2*run n x (k+2)))) := by
  obtain ⟨c,e,hl,hu,h⟩ := centered hx k
  have hp : k < 2^k := Nat.lt_two_pow_self
  have ha := cases_step hx (k+1)
  change 2*run n x (k+1) = run n x (k+2) ∨
    2*run n x (k+1) = run n x (k+2)+(n+(k+1)+1) at ha
  have hb : run n x (k+2) < n+(k+1)+1 := Nat.mod_lt _ (by omega)
  have hc : run n x (k+1) < n+k+1 := Nat.mod_lt _ (by omega)
  have hp' : 2^(k+1) = 2^k*2 := Nat.pow_succ _ _
  rw [Nat.pow_succ] at he
  have hh : run n x (k+1) + 2^(k+1)*(2*c) + 2^k = 2^(k+1)*x + e := by
    rw [← Nat.mul_assoc,← he]; exact h
  have high : x ≤ 2*c+2 := by
    apply Classical.byContradiction
    intro hbad
    have ht := Nat.mul_le_mul_left (2^(k+1)) (show 2*c+3 ≤ x by omega)
    rw [Nat.mul_add] at ht
    omega
  have hh' : 2*c ≤ x := by
    apply Classical.byContradiction
    intro hbad
    have ht := Nat.mul_le_mul_left (2^(k+1)) (show x+1 ≤ 2*c by omega)
    rw [Nat.mul_add,Nat.mul_one] at ht
    omega
  have hcases : x=2*c ∨ x=2*c+1 ∨ x=2*c+2 := by omega
  rcases hcases with h0|h1|h2
  · have hr : run n x (k+1) ≤ 2^k := by
      have hq := congrArg (fun y => 2^(k+1)*y) h0
      omega
    have hfirst : ¬ n+(k+1)+1 ≤ 2*run n x (k+1) := by omega
    have hsecond : ¬ n+(k+2)+1 ≤ 2*run n x (k+2) := by omega
    exact iff_of_true (by rw [h0]; simp) (iff_of_false hfirst hsecond)
  · subst x; rw [Nat.mul_add,Nat.mul_one] at hh; omega
  · subst x; rw [Nat.mul_add] at hh; omega

end RumorH1.Barrier
#print axioms RumorH1.Barrier.parity_code
#print axioms RumorH1.Barrier.barrier_family
#print axioms RumorH1.Barrier.attain
#print axioms RumorH1.Barrier.centered
#print axioms RumorH1.Barrier.close_mod
#print axioms RumorH1.Barrier.separate
#print axioms RumorH1.Barrier.no_merge
