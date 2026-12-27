import H1Core

namespace RumorH1.Pivot
open RumorH1

private theorem bounds {n x : Nat} (hx : x ≤ n) (k : Nat) :
    run n x k ≤ n+k := by
  cases k with
  | zero => exact hx
  | succ k => rw [run]; exact Nat.le_of_lt (Nat.mod_lt _ (by omega))

private theorem cases_step {n x : Nat} (hx : x ≤ n) (k : Nat) :
    2 * run n x k = run n x (k+1) ∨
    2 * run n x k = run n x (k+1) + (n+k+1) := by
  have h := bounds hx k
  rw [run]
  by_cases hs : 2 * run n x k < n+k+1
  · left; rw [Nat.mod_eq_of_lt hs]
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem up {n x q : Nat} (hx : x ≤ n) (k : Nat)
    (h : run n x k + 2^k*q + 2*2^k < n+k+2) :
    x+q < n ∧ run n (x+q) k = run n x k + 2^k*q := by
  induction k with
  | zero => simp only [run, Nat.pow_zero, Nat.one_mul] at *; exact ⟨by omega,trivial⟩
  | succ k ih =>
    have hs := cases_step hx k
    have hp := Nat.two_pow_pos k
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at h ⊢
    obtain ⟨ha,hb⟩ := ih (by omega)
    refine ⟨ha, ?_⟩
    rw [show run n (x+q) (k+1) = 2 * run n (x+q) k % (n+k+1) from rfl,hb]
    rcases hs with hs | hs
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

private theorem down {n x q : Nat} (hx : x ≤ n) (k : Nat)
    (h : 2^k*q ≤ run n x k) :
    q ≤ x ∧ run n (x-q) k + 2^k*q = run n x k := by
  induction k with
  | zero => simp only [run, Nat.pow_zero, Nat.one_mul] at *; omega
  | succ k ih =>
    have hs := cases_step hx k
    have lt : run n x (k+1) < n+k+1 := Nat.mod_lt _ (by omega)
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at h ⊢
    obtain ⟨ha,hb⟩ := ih (by omega)
    refine ⟨ha, ?_⟩
    rw [show run n (x-q) (k+1) = 2 * run n (x-q) k % (n+k+1) from rfl]
    rcases hs with hs | hs
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- If the last quotient is one, dropping it gives a genuine even partner. -/
theorem drop_last {n x k q : Nat} (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hb : 2 * run n x k = run n x (k+1) + (n+k+1)) :
    Eset n (k+1) (run n x (k+1)) := by
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at hm
  obtain ⟨ha,hb'⟩ := down (q := q) hx k (by omega)
  have lt : run n x (k+1) < n+k+1 := Nat.mod_lt _ (by omega)
  refine ⟨x-q, by omega, by omega, ?_⟩
  rw [show run n (x-q) (k+1) = 2 * run n (x-q) k % (n+k+1) from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

/-- At an aligned horizon all unpaired odd-seed endpoints lie in a short
interval at the upper edge. The partners must start strictly below n. -/
theorem upper_band {n x k q : Nat} (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hn : ¬ Eset n (k+1) (run n x (k+1))) :
    n+(k+1)+2 ≤ run n x (k+1) + 2*2^(k+1) := by
  have hb := (cases_step hx k).resolve_right (fun h => hn (drop_last hx ho hq hm h))
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at hm
  rw [Nat.pow_succ]
  apply Classical.byContradiction
  intro hh
  obtain ⟨ha,hb'⟩ := up (q := q) hx k (by omega)
  have lt : run n x (k+1) < n+k+1 := Nat.mod_lt _ (by omega)
  apply hn
  refine ⟨x+q, ha, by omega, ?_⟩
  rw [show run n (x+q) (k+1) = 2 * run n (x+q) k % (n+k+1) from rfl,hb', Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- Follow the proposed positive shift. Its first equality with a modulus
is recorded exactly, including a possible contact at the initial layer. -/
private theorem up_exact {n x q : Nat} (hev : n%2 = 0) (hoe : (x+q)%2 = 0) (hx : x ≤ n) (k : Nat)
    (large : 2*2^k ≤ n+k+1)
    (h : run n x k + 2^k*q ≤ n+k) :
    (x+q < n ∧ run n (x+q) k = run n x k + 2^k*q) ∨
    ∃ d ≤ k, (n+k-d)%2 = 0 ∧ run n x k + 2^k*q + 2*2^d = n+k+2 := by
  induction k with
  | zero =>
    simp only [run, Nat.pow_zero, Nat.one_mul, Nat.add_zero] at *
    by_cases he : x+q = n
    · right
      refine ⟨0, by omega, ?_, by omega⟩
      omega
    · exact Or.inl ⟨by omega,trivial⟩
  | succ k ih =>
    have hs := cases_step hx k
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at h ⊢
    rw [Nat.pow_succ] at large
    have hp := Nat.two_pow_pos k
    by_cases he : run n x (k+1) + 2 * (2^k * q) = n+(k+1)
    · right
      refine ⟨0,by omega,?_,by simp only [Nat.pow_zero]; omega⟩
      rcases hs with hs | hs
      · omega
      have hd : run n x k + 2^k*q = n+k+1 := by omega
      cases k with
      | zero => simp only [run, Nat.pow_zero, Nat.one_mul] at hd; omega
      | succ k =>
        have hprev := cases_step hx k
        rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at hd
        omega
    have hh : run n x k + 2^k*q ≤ n+k := by omega
    rcases ih (by omega) hh with ⟨ha,hb⟩ | ⟨d,hd,heven,heq⟩
    · left
      refine ⟨ha, ?_⟩
      rw [show run n (x+q) (k+1) = 2 * run n (x+q) k % (n+k+1) from rfl,hb]
      rcases hs with hs | hs
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · right
      have hd' := Nat.pow_le_pow_right (by decide : 0 < 2) hd
      refine ⟨d+1, by omega, by omega, ?_⟩
      rw [Nat.pow_succ]
      omega

/-- Every missing even partner gives one explicit exceptional endpoint. -/
theorem exact_band {n x k q : Nat} (he : n%2 = 0) (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hn : ¬ Eset n (k+1) (run n x (k+1))) :
    ∃ d, 1 ≤ d ∧ d ≤ k+1 ∧ (n+(k+1)-d)%2 = 0 ∧
      run n x (k+1) + 2*2^d = n+(k+1)+2 := by
  have hb := (cases_step hx k).resolve_right (fun h => hn (drop_last hx ho hq hm h))
  have lt : run n x (k+1) < n+k+1 := Nat.mod_lt _ (by omega)
  have hl := Nat.mul_le_mul_left (2^(k+1)) (show 1 ≤ q by omega)
  rw [← hm,Nat.pow_succ] at hl
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at hm
  rcases up_exact (q := q) he (by omega) hx k (by omega) (by omega) with ⟨ha,hb'⟩ | ⟨d,hd,hp,hd'⟩
  · exfalso
    apply hn
    refine ⟨x+q, ha, by omega, ?_⟩
    rw [show run n (x+q) (k+1) = 2 * run n (x+q) k % (n+k+1) from rfl,hb',
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · refine ⟨d+1, by omega, by omega, by omega, ?_⟩
    rw [Nat.pow_succ]
    omega

private theorem propagate {n x i : Nat} (hx : x ≤ n)
    (hi : n+i+2 ≤ run n x i + 2*2^i) {j : Nat} (hij : i ≤ j) :
    n+j+2 ≤ run n x j + 2*2^j := by
  induction j with
  | zero => have h : i = 0 := by omega
            subst i
            exact hi
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact hi
    have hh := ih (by omega)
    have hs := cases_step hx j
    rw [Nat.pow_succ]
    omega

/-- Two alignments remove every odd seed, including the exceptional band. -/
theorem two_pivots {n x i j p q : Nat} (hx : x ≤ n) (ho : x%2 = 1)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1) (hl : 3 ≤ q)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q) :
    Eset n (j+1) (run n x (j+1)) := by
  by_cases he : Eset n (i+1) (run n x (i+1))
  · obtain ⟨y,hy,hye,hv⟩ := he
    refine ⟨y,hy,hye,?_⟩
    have h := tail_eq n y x (i+1) hv (j-i)
    rwa [show i+1+(j-i) = j+1 by omega] at h
  · have hb := propagate hx (upper_band hx ho hp hi he) (j := j) hij
    have hm := Nat.mul_le_mul_left (2^(j+1)) hl
    rw [← hj, Nat.pow_succ] at hm
    have lt : run n x (j+1) < n+j+1 := Nat.mod_lt _ (by omega)
    exact drop_last hx ho hq hj ((cases_step hx j).resolve_left (by omega))

private theorem small_propagate {n x i : Nat} (hx : x ≤ n)
    (hi : n+i+2 ≤ run n x i + 2^i) {j : Nat} (hij : i ≤ j) :
    n+j+2 ≤ run n x j + 2^j := by
  induction j with
  | zero => have h : i = 0 := by omega
            subst i
            exact hi
  | succ j ih =>
    by_cases he : i = j+1
    · subst i; exact hi
    have hh := ih (by omega)
    have hs := cases_step hx j
    rw [Nat.pow_succ]
    omega

private theorem size_back {n j : Nat} (he : n+j+1 = 2^(j+1)) {k : Nat} (hk : k ≤ j) :
    2*2^k ≤ n+k+1 := by
  induction j generalizing n k with
  | zero => have h : k = 0 := by omega
            subst k; omega
  | succ j ih =>
    rw [Nat.pow_succ] at he
    by_cases h : k = j+1
    · subst k; omega
    have hp : j+1 < 2^(j+1) := Nat.lt_two_pow_self
    have h' := ih (n := 2^(j+1)-(j+1)) (by omega) (k := k) (by omega)
    omega

private theorem exact_propagate {n x i j : Nat} (hx : x ≤ n)
    (he : n+j+1 = 2^(j+1)) (hi : n+i+2 = run n x i + 2*2^i)
    {l : Nat} (hil : i ≤ l) (hl : l ≤ j) :
    n+l+2 = run n x l + 2*2^l := by
  induction l with
  | zero => have h : i = 0 := by omega
            subst i; exact hi
  | succ l ih =>
    by_cases h : i = l+1
    · subst i; exact hi
    have hh := ih (by omega) (by omega)
    have hs := cases_step hx l
    have hm := size_back he hl
    rw [Nat.pow_succ] at hm ⊢
    have ht : run n x (l+1) < n+l+1 := Nat.mod_lt _ (by omega)
    omega

private theorem two_at_power {n j : Nat} (h4 : 4 ≤ n) (he : n+j+1 = 2^(j+1)) :
    run n 2 (j+1) = 2 := by
  have h0 : ∀ k < j, run n 2 k = 2*2^k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have ha := size_back he (k := k+2) (by omega)
      rw [Nat.pow_succ, Nat.pow_succ] at ha
      have hp := Nat.two_pow_pos k
      rw [run, ih (by omega), Nat.mod_eq_of_lt (by omega), Nat.pow_succ]
      omega
  cases j with
  | zero => simp at he; omega
  | succ j =>
    rw [Nat.pow_succ, Nat.pow_succ] at he
    have hh : run n 2 (j+1) = 1 := by
      rw [run, h0 j (by omega), Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [run,hh,Nat.mod_eq_of_lt (by omega)]

theorem odd_cover_any {n x i j p q : Nat} (hne : n%2 = 0) (h4 : 4 ≤ n)
    (hx : x ≤ n) (ho : x%2 = 1)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q) :
    Eset n (j+1) (run n x (j+1)) := by
  by_cases hl : 3 ≤ q
  · exact two_pivots hx ho hij hp hq hl hi hj
  have he : q = 1 := by omega
  subst q
  rw [Nat.mul_one] at hj
  by_cases hm : Eset n (i+1) (run n x (i+1))
  · obtain ⟨y,hy,hye,hv⟩ := hm
    refine ⟨y,hy,hye,?_⟩
    have h := tail_eq n y x (i+1) hv (j-i)
    rwa [show i+1+(j-i) = j+1 by omega] at h
  obtain ⟨d,_,hd,_,hv⟩ := exact_band hne hx ho hp hi hm
  have ht : run n x (j+1) < n+j+1 := Nat.mod_lt _ (by omega)
  rcases Nat.lt_or_eq_of_le hd with hd | hd
  · have hw := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ i by omega)
    have hs := small_propagate (i := i+1) hx (by rw [Nat.pow_succ]; omega) (j := j) hij
    apply drop_last (q := 1) hx ho (by decide) (by rw [Nat.mul_one]; exact hj)
    rw [Nat.pow_succ] at hj
    exact (cases_step hx j).resolve_left (by omega)
  · subst d
    have hs := exact_propagate hx hj hv.symm hij (Nat.le_refl j)
    refine ⟨2, by omega, by decide, ?_⟩
    rw [two_at_power h4 hj]
    have hs' := cases_step hx j
    rw [Nat.pow_succ] at hj
    omega

/-- All seeds are covered. The boundary uses the two-step theorem of H1Core. -/
theorem full_cover {n i j p q : Nat} (hn : n%2 = 0) (h4 : 4 ≤ n)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q) :
    MLe n (j+1) := by
  apply (Aset_eq_Eset_iff_MLe n (j+1)).mp
  intro v
  constructor
  · rintro ⟨x,hx,rfl⟩
    have small : ∀ a, a < n → Eset n (j+1) (run n a (j+1)) := by
      intro a ha
      by_cases he : a%2 = 0
      · exact ⟨a,ha,he,rfl⟩
      · exact odd_cover_any hn h4 (by omega) (by omega) hij hp hq hi hj
    rcases Nat.lt_or_eq_of_le hx with h | h
    · exact small _ h
    subst x
    obtain ⟨ha,hb⟩ := boundary_merge_two hn h4
    have hc := tail_eq _ _ _ _ hb (j-1)
    rw [show 2+(j-1) = j+1 by omega] at hc
    rw [hc]
    exact small _ ha
  · rintro ⟨a,ha,_,rfl⟩
    exact ⟨a, by omega,rfl⟩

theorem same_deadline {n i j p q A : Nat} (hn : n%2 = 0) (h4 : 4 ≤ n)
    (hij : i < j) (hp : p%2 = 1) (hq : q%2 = 1)
    (hi : n+i+1 = 2^(i+1)*p) (hj : n+j+1 = 2^(j+1)*q)
    (ha : n+j+1 ≤ A) : DeadBy n A ↔ DeadBy (n-1) A := by
  have h := full_cover hn h4 hij hp hq hi hj
  have hh : MLe n (A-n) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := h x hx
    refine ⟨y,hy,?_⟩
    have he := tail_eq _ _ _ _ hxy (A-n-(j+1))
    rwa [show j+1+(A-n-(j+1)) = A-n by omega] at he
  rw [deadBy_even hn (by omega) (by omega), and_iff_left hh]

private theorem mirror_shift {n x q : Nat} (hx : x ≤ n)
    (hq : 1 ≤ q) (_hl : 2 < x+q) (k : Nat)
    (lt : run n x k + 2^k*q ≤ n+k+1)
    (pos : 1 ≤ run n x k) :
    run n (n+2-(x+q)) k + run n x k + 2^k*q = n+k+2 := by
  induction k with
  | zero => simp only [run,Nat.pow_zero,Nat.one_mul] at *; omega
  | succ k ih =>
    have hs := cases_step hx k
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at lt ⊢
    have hh := ih (by omega) (by omega)
    have hp : 1 ≤ 2^k*q := Nat.mul_pos (Nat.two_pow_pos k) hq
    rw [show run n (n+2-(x+q)) (k+1) = 2*run n (n+2-(x+q)) k % (n+k+1) from rfl]
    rcases hs with hs|hs
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Even when an odd seed has no even partner, its mirror endpoint does. -/
theorem mirror_cover {n x k q : Nat} (h4 : 4 ≤ n) (he : n%2 = 0) (hx : x ≤ n) (ho : x%2 = 1)
    (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hn : ¬ Eset n (k+1) (run n x (k+1))) :
    ∃ y, y < n ∧ y%2 = 0 ∧ run n y (k+1) + run n x (k+1) = n+(k+1)+2 := by
  have hb := (cases_step hx k).resolve_right (fun h => hn (drop_last hx ho hq hm h))
  have ht : run n x (k+1) < n+k+1 := Nat.mod_lt _ (by omega)
  have hz : 0 < run n x (k+1) := by
    apply Classical.byContradiction
    intro hz
    exact hn ⟨0,by omega,by decide,by rw [run_zero];omega⟩
  have hlo : 2 < run n x (k+1) := by
    apply Classical.byContradiction
    intro h
    obtain ⟨d,hd,hle,_,hv⟩ := exact_band he hx ho hq hm hn
    have hp := Nat.mul_le_mul_left (2^(k+1)) (show 1 ≤ q by omega)
    rw [← hm] at hp
    rcases Nat.lt_or_eq_of_le hle with hs|hs
    · have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (show d ≤ k by omega)
      rw [Nat.pow_succ] at hp
      by_cases hq1 : q = 1
      · subst q
        rw [Nat.mul_one] at hm
        exact hn ⟨2,by omega,by decide,by rw [two_at_power h4 hm]; omega⟩
      · have hg := Nat.mul_le_mul_left (2^(k+1)) (show 3 ≤ q by omega)
        rw [← hm,Nat.pow_succ] at hg
        omega
    · subst d
      have hq2 : q = 2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (k+1)) (by omega)
      omega
  have hsum : 2 < x+q := by
    apply Classical.byContradiction
    intro h
    have h1 : x = 1 := by omega
    have hq1 : q = 1 := by omega
    subst x; subst q
    rw [Nat.mul_one] at hm
    have hc : ∀ l ≤ k, run n 1 l = 2^l := by
      intro l hl
      induction l with
      | zero => rfl
      | succ l ih =>
        have ha := size_back hm hl
        rw [Nat.pow_succ] at ha
        have hp := Nat.two_pow_pos l
        rw [run, ih (by omega),Nat.mod_eq_of_lt (by omega),Nat.pow_succ];omega
    have ha := hc k (by omega)
    rw [Nat.pow_succ] at hm
    omega
  rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc 2 (2^k) q] at hm
  have hg := mirror_shift (q := q) hx (by omega) hsum k (by omega) (by omega)
  have hu : x+q ≤ n+2 := by
    have hw : ∀ l, run n x l + 2^l*q ≤ n+l+1 → x+q ≤ n+1 := by
      intro l
      induction l with
      | zero => simp only [run,Nat.pow_zero,Nat.one_mul]; omega
      | succ l ih =>
        intro hl
        have hh := cases_step hx l
        rw [Nat.pow_succ, Nat.mul_comm (2^l) 2, Nat.mul_assoc 2 (2^l) q] at hl
        exact ih (by omega)
    have := hw k (by omega)
    omega
  refine ⟨n+2-(x+q), by omega, by omega, ?_⟩
  rw [show run n (n+2-(x+q)) (k+1) = 2*run n (n+2-(x+q)) k % (n+k+1) from rfl,
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A dying mirror forces a surviving orbit to 2 exactly at the
mirror's first zero, and the two were still mirrors at the previous step. -/
private theorem forced_two {n x y : Nat} (hx : x ≤ n) (hy : y ≤ n)
    (hs : ¬ Dies n x) (i : Nat)
    (hm : run n x i + run n y i = n+i+2)
    (k : Nat) (hk : run n y (i+k) = 0) :
    ∃ l, i ≤ l ∧ l < i+k ∧ 2*run n x l = n+l+3 ∧
      run n x (l+1) = 2 ∧ run n y (l+1) = 0 := by
  induction k generalizing i with
  | zero =>
    have h := bounds hx i
    rw [Nat.add_zero] at hk
    omega
  | succ k ih =>
    have h1 := cases_step hx i
    have h2 := cases_step hy i
    have ha : run n x (i+1) ≠ 0 := fun h => hs ⟨i+1,h⟩
    rw [show i+(k+1) = i+1+k by omega] at hk
    have hb : run n x (i+1) ≠ run n y (i+1) := by
      intro h
      exact hs ⟨i+1+k, (tail_eq n x y (i+1) h k).trans hk⟩
    have hu := bounds hx (i+1)
    have hv := bounds hy (i+1)
    by_cases he : run n x (i+1)+run n y (i+1) = n+(i+1)+2
    · obtain ⟨l,hl,hl',hc,hd,he'⟩ := ih _ he hk
      exact ⟨l,by omega,by omega,hc,hd,he'⟩
    · exact ⟨i,by omega,by omega,by omega,by omega,by omega⟩

theorem first_bad_hits_two {n x k q A : Nat} (h4 : 4 ≤ n) (he : n%2 = 0)
    (hx : x ≤ n) (ho : x%2 = 1) (hq : q%2 = 1) (hm : n+k+1 = 2^(k+1)*q)
    (hs : ¬ Dies n x) (ht : n+k+1 ≤ A) (hd : DeadBy (n-1) A) :
    ∃ y l, y < n ∧ y%2 = 0 ∧ k+1 ≤ l ∧ n+l+1 ≤ A ∧
      2*run n x l = n+l+3 ∧ run n x (l+1) = 2 ∧ run n y (l+1) = 0 := by
  have ev : ∀ y < n, y%2 = 0 → run n y (A-n) = 0 := by
    intro y hy hye
    by_cases hz : y = 0
    · subst y; exact run_zero n _
    have hw := hd (y/2) (by omega) (by omega)
    rw [show A-(n-1) = A-n+1 by omega, restart, show n-1+1 = n by omega,
        show 2*(y/2) = y by omega, Nat.mod_eq_of_lt hy] at hw
    exact hw
  have hn : ¬ Eset n (k+1) (run n x (k+1)) := by
    rintro ⟨y,hy,he',h⟩
    exact hs (dies_of_merge h.symm ⟨_,ev y hy he'⟩)
  obtain ⟨y,hy,hy',hv⟩ := mirror_cover h4 he hx ho hq hm hn
  have hw : run n y (k+1+(A-n-(k+1))) = 0 := by
    rw [show k+1+(A-n-(k+1)) = A-n by omega]
    exact ev y hy hy'
  obtain ⟨l,hl,hl',ha,hb,hc⟩ := forced_two hx (by omega : y ≤ n) hs (k+1) (by omega) _ hw
  exact ⟨y,l,hy,hy',hl,by omega,ha,hb,hc⟩

private theorem four_case {n y : Nat} (hn : 26 ≤ n)
    (hy : (n%32 = 2 ∧ 16*y = 9*n-18) ∨
          (n%32 = 10 ∧ 16*y = 5*n-18) ∨
          (n%32 = 18 ∧ 16*y = 13*n-10) ∨
          (n%32 = 26 ∧ 16*y = n-26)) :
    y < n ∧ y%2 = 0 ∧ run n y 4 = n-26 := by
  refine ⟨by omega, by omega, ?_⟩
  have h0 : y ≤ n := by omega
  have a := cases_step h0 0
  have b := cases_step h0 1
  have c := cases_step h0 2
  have d := cases_step h0 3
  have e := bounds h0 1
  have f := bounds h0 2
  have g := bounds h0 3
  have h := bounds h0 4
  change 2*y = run n y 1 ∨ 2*y = run n y 1 + (n+0+1) at a
  simp only [Nat.reduceAdd] at a b c d
  rcases hy with ha|ha|ha|ha <;> omega

/-- A complete four-step descent for all n = 2 mod 8, n at least 26. -/
theorem four_cover {n : Nat} (hn : 26 ≤ n) (hm : n%8 = 2) : MLe n 4 := by
  have hex : ∃ y, y < n ∧ y%2 = 0 ∧ run n y 4 = n-26 := by
    have cases32 : n%32 = 2 ∨ n%32 = 10 ∨ n%32 = 18 ∨ n%32 = 26 := by omega
    rcases cases32 with h|h|h|h
    · exact ⟨(9*n-18)/16,four_case hn (by omega)⟩
    · exact ⟨(5*n-18)/16,four_case hn (by omega)⟩
    · exact ⟨(13*n-10)/16,four_case hn (by omega)⟩
    · exact ⟨(n-26)/16,four_case hn (by omega)⟩
  have ho : ∀ x, x < n → x%2 = 1 → Eset n 4 (run n x 4) := by
    intro x hx hxo
    by_cases h : Eset n 2 (run n x 2)
    · obtain ⟨y,hy,hye,hxy⟩ := h
      exact ⟨y,hy,hye,tail_eq n y x 2 hxy 2⟩
    obtain ⟨d,hd,hl,he,hv⟩ := exact_band (k := 1) (q := (n+2)/4) (by omega : n%2 = 0)
      (by omega : x ≤ n) hxo (by omega) (by simp;omega) h
    have hd' : d = 2 := by omega
    subst d
    have h8 : 2*2^2 = (8:Nat) := rfl
    have h3 := cases_step (show x ≤ n by omega) 2
    have h4 := cases_step (show x ≤ n by omega) 3
    have h3' : run n x 3 < n+2+1 := Nat.mod_lt _ (by omega)
    have h4' : run n x 4 < n+3+1 := Nat.mod_lt _ (by omega)
    simp only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] at hv h3 h4
    obtain ⟨y,hy,hye,hw⟩ := hex
    exact ⟨y,hy,hye,by omega⟩
  intro x hx
  rcases hx with ⟨hx,hxo⟩|heq
  · obtain ⟨y,hy,hye,hh⟩ := ho x hx hxo
    exact ⟨y,⟨hy,Or.inr (Or.inl hye)⟩,hh.symm⟩
  · subst x
    obtain ⟨ha,hb⟩ := boundary_merge_two (by omega : n%2 = 0) (by omega)
    exact ⟨_,⟨ha,Or.inl rfl⟩,tail_eq _ _ _ 2 hb 2⟩

end RumorH1.Pivot
#print axioms RumorH1.Pivot.four_cover
#print axioms RumorH1.Pivot.first_bad_hits_two
#print axioms RumorH1.Pivot.mirror_cover
#print axioms RumorH1.Pivot.same_deadline
#print axioms RumorH1.Pivot.odd_cover_any
#print axioms RumorH1.Pivot.exact_band
#print axioms RumorH1.Pivot.upper_band
#print axioms RumorH1.Pivot.full_cover
