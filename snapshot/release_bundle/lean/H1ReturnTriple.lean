import H1ReturnGap

/-! A177356 H1, round 24. Three returns with a common initial quotient word. -/
namespace RumorH1.ReturnTriple
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SmallHit
  RumorH1.SecondDiff RumorH1.FirstHit RumorH1.ReturnGap

/-- Fold the suffix of a return onto a common grid. The bound for e is
independent of the suffix length. -/
theorem suffix_grid {B z l J : Nat} (hz : z ≤ B) (hl : l ≤ J)
    (hr : run B z l = 1) :
    ∃ y e : Nat, y < 2^J ∧ e ≤ 2*2^J ∧ B*y + e = 2^J*z := by
  let u := bits B z l
  have hu : u.length = l := bits_length B z l
  have hb : Binary u := bits_mem hz l
  have hd := dw_bound hb
  have hc := Cw_lt_pow u hb
  rw [hu] at hd hc
  have ha : 1 + Cw u * B + Dw u = 2^l*z := by
    have h := run_affine B z l hz
    rw [hr] at h
    exact h
  let f := 2^(J-l)
  have hf : 0 < f := Nat.pow_pos (by decide)
  have he : 2^J = 2^l*f := by
    unfold f
    rw [← Nat.pow_add, Nat.add_sub_of_le hl]
  refine ⟨Cw u*f, (1+Dw u)*f, ?_, ?_, ?_⟩
  · rw [he]
    exact Nat.mul_lt_mul_of_pos_right hc hf
  · rw [he, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right f (by omega)
  · have heq := congrArg (fun n => n*f) ha
    rw [he]
    grind

/-- Integer determinant obstruction. T is the layer just after the common
prefix. The three suffixes start at T, T+p, T+p+r. -/
theorem determinant {T p r Q W x y z a b c u v w : Nat}
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hW : 0 < W)
    (hs : x = z+(p+r)*Q) (hm : y = z+r*Q)
    (ha : a < W) (hu : u ≤ 2*W) (hv : v ≤ 2*W) (hw : w ≤ 2*W)
    (h0 : T*a + u = W*x) (h1 : (T+p)*b + v = W*y)
    (h2 : (T+p+r)*c + w = W*z)
    (hlo : 2*T+p*r < p*r*Q)
    (hhi : (p*r+2*(p+r))*W ≤ T+p) : False := by
  have hL : 2*W ≤ (p+r)*W := by
    exact Nat.mul_le_mul_right W (by omega)
  have hbase : T*c + (p+r)*W*Q ≤ T*a + (p+r)*W := by
    have hid : T*a + u = T*c + (p+r)*c + w + (p+r)*W*Q := by grind
    omega
  have hbig : T*(p*r*c + 2*(p+r)*W) < T*(p*r*a) := by
    have hlt := Nat.mul_lt_mul_of_pos_right hlo
      (Nat.mul_pos (show 0 < p+r by omega) hW)
    have hle := Nat.mul_le_mul_left (p*r) hbase
    grind
  have hgap : p*r*c + 2*(p+r)*W < p*r*a :=
    Nat.lt_of_mul_lt_mul_left hbig
  have ht : p*r*a + 2*(p+r)*W < T+p := by
    have hlt := Nat.mul_lt_mul_of_pos_left ha (Nat.mul_pos hp hr)
    rw [Nat.add_mul] at hhi
    omega
  have herror : r*u + p*w ≤ 2*(p+r)*W := by
    have hle := Nat.add_le_add (Nat.mul_le_mul_left r hu) (Nat.mul_le_mul_left p hw)
    grind
  have hmid : (p+r)*v ≤ 2*(p+r)*W := by
    have hle := Nat.mul_le_mul_left (p+r) hv
    grind
  have hid : (T+p)*(r*a+p*c) + p*r*c + (r*u+p*w) =
      (T+p)*((p+r)*b) + p*r*a + (p+r)*v := by grind
  have hgt : (T+p)*((p+r)*b) < (T+p)*(r*a+p*c) := by omega
  have horder : (p+r)*b + 1 ≤ r*a+p*c := Nat.lt_of_mul_lt_mul_left hgt
  have hstep := Nat.mul_le_mul_left (T+p) horder
  rw [Nat.mul_succ] at hstep
  omega


def pref (T d : Nat) := Cw (bits T 1 d)

private theorem pref_drop {T k d : Nat} (ht : 1 ≤ T)
    (he : pref T d = pref (T+k) d) :
    run T 1 d = run (T+k) 1 d + k * pref T d := by
  have hw := Cw_inj ((bits_length T 1 d).trans (bits_length (T+k) 1 d).symm)
    (bits_mem ht d) (bits_mem (by omega : 1 ≤ T+k) d) he
  have ha := run_affine T 1 d ht
  have hb := run_affine (T+k) 1 d (by omega)
  rw [← hw,Nat.mul_add] at hb
  unfold pref
  rw [Nat.mul_comm k]
  omega

private theorem suffix_of_return {T d h H : Nat} (ht : 1 ≤ T)
    (hd : d ≤ h) (hh : h ≤ H) (he : run T 1 h = 1) :
    ∃ y e : Nat, y < 2^(H-d) ∧ e ≤ 2*2^(H-d) ∧
      (T+d)*y + e = 2^(H-d)*run T 1 d := by
  apply suffix_grid (l := h-d) (run_le_layer ht d) (by omega)
  rw [← run_add, Nat.add_sub_of_le hd, he]

/-- The gaps between starts need not coincide with the return lengths. -/
theorem triple {T p r d h i j H : Nat}
    (ht : 1 ≤ T) (hp : 1 ≤ p) (hr : 1 ≤ r)
    (h0 : run T 1 h = 1) (h1 : run (T+p) 1 i = 1) (h2 : run (T+p+r) 1 j = 1)
    (hh : d ≤ h ∧ h ≤ H) (hi : d ≤ i ∧ i ≤ H) (hj : d ≤ j ∧ j ≤ H)
    (he1 : pref T d = pref (T+p) d) (he2 : pref T d = pref (T+p+r) d)
    (hlo : 2*(T+d)+p*r < p*r*pref T d) :
    T+d+p < (p*r+2*(p+r))*2^(H-d) := by
  obtain ⟨a,u,ha,hu,ha'⟩ := suffix_of_return ht hh.1 hh.2 h0
  obtain ⟨b,v,_,hv,hb'⟩ := suffix_of_return (by omega) hi.1 hi.2 h1
  obtain ⟨c,w,_,hw,hc'⟩ := suffix_of_return (by omega) hj.1 hj.2 h2
  have hdrop := pref_drop (k := p+r) ht (d := d) (by rwa [← Nat.add_assoc])
  rw [← Nat.add_assoc] at hdrop
  have hmid := pref_drop (T := T+p) (k := r) (by omega) (he1.symm.trans he2)
  rw [← he1] at hmid
  rw [show T+p+d = T+d+p by omega] at hb'
  rw [show T+p+r+d = T+d+p+r by omega] at hc'
  apply Nat.lt_of_not_ge
  intro hhi
  exact determinant hp hr (Nat.pow_pos (by decide)) hdrop hmid ha hu hv hw
    ha' hb' hc' hlo hhi


theorem pref_bounds {T d : Nat} (ht : 1 ≤ T) :
    T * pref T d ≤ 2^d ∧ 2^d ≤ (T+d)*(pref T d+1) := by
  have ha := run_affine T 1 d ht
  have hr := run_le_layer ht d
  have hd := (weight_sandwich (bits T 1 d)).2
  rw [bits_length] at hd
  rw [Nat.mul_one, Nat.mul_comm (Cw _)] at ha
  unfold pref
  rw [Nat.mul_succ, Nat.add_mul]
  exact ⟨by omega, by omega⟩

/-- At most two possible prefix codes for the entire window. -/
theorem two_codes {N L d T : Nat} (hn : 1 ≤ N) (ht : N ≤ T) (hu : T ≤ N+L)
    (hs : 2^d*(L+d) < N*N) :
    pref T d ≤ 2^d/N ∧ 2^d/N ≤ pref T d+1 := by
  obtain ⟨hl,hr⟩ := pref_bounds (d := d) (by omega : 1 ≤ T)
  have hlo := Nat.le_trans (Nat.mul_le_mul_right _ ht) hl
  rw [Nat.mul_comm] at hlo
  have hi := Nat.le_trans hr (Nat.mul_le_mul_right _ (show T+d ≤ N+(L+d) by omega))
  let a := 2^d/N
  have ha : a*N ≤ 2^d := Nat.div_mul_le_self _ _
  have hb : a*(L+d) < N := by
    have hh := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ ha) hs
    rw [Nat.mul_right_comm] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  refine ⟨(Nat.le_div_iff_mul_le hn).mpr hlo, ?_⟩
  change a ≤ pref T d+1
  apply Nat.le_of_not_gt
  intro hg
  have h1 := Nat.mul_le_mul_right N hg
  have h2 := Nat.mul_le_mul_right (L+d) (Nat.le_of_lt hg)
  rw [Nat.succ_mul] at h1
  rw [Nat.add_mul, Nat.mul_comm N, Nat.mul_comm (L+d)] at hi
  omega

structure Window (N L d H m q : Nat) : Prop where
  positive : 1 ≤ N
  spacing : 1 ≤ m
  narrow : 2^d*(L+d) < N*N
  prefixLower : (N+L+d)*(q+1) < 2^d
  curvature : 2*(N+L+d) < m*m*q
  suffixUpper : (L*L+2*L)*2^(H-d) ≤ N

def LongHit (N L d H T : Nat) : Prop :=
  N ≤ T ∧ T ≤ N+L ∧ ∃ h, d ≤ h ∧ h ≤ H ∧ run T 1 h = 1

theorem no_three {N L d H m q T U V : Nat} (w : Window N L d H m q)
    (ht : LongHit N L d H T) (hu : LongHit N L d H U) (hv : LongHit N L d H V)
    (htu : T+m ≤ U) (huv : U+m ≤ V)
    (h1 : pref T d = pref U d) (h2 : pref T d = pref V d) : False := by
  obtain ⟨ht1,ht2,h,ha,hb,hc⟩ := ht
  obtain ⟨_,_,i,ia,ib,ic⟩ := hu
  obtain ⟨_,hv2,j,ja,jb,jc⟩ := hv
  have hn := w.positive
  have hm := w.spacing
  let p := U-T
  let r := V-U
  have hp : m ≤ p := by unfold p; omega
  have hr : m ≤ r := by unfold r; omega
  have hU : T+p = U := by unfold p; omega
  have hV : T+p+r = V := by unfold r; omega
  have hl : p+r ≤ L := by omega
  have hQ : q+1 ≤ pref T d := by
    have hs := (pref_bounds (d := d) (by omega : 1 ≤ T)).2
    have hs' := w.prefixLower
    apply Nat.lt_of_not_ge
    intro hle
    have hl' := Nat.mul_le_mul (show T+d ≤ N+L+d by omega) (show pref T d+1 ≤ q+1 by omega)
    omega
  have hlow : 2*(T+d)+p*r < p*r*pref T d := by
    have hle := Nat.mul_le_mul_right q (Nat.mul_le_mul hp hr)
    have hq := Nat.mul_le_mul_left (p*r) hQ
    rw [Nat.mul_succ] at hq
    have hc' := w.curvature
    omega
  rw [← hU] at ic h1
  rw [← hV] at jc h2
  have hf := triple (by omega : 1 ≤ T) (by omega : 1 ≤ p) (by omega : 1 ≤ r)
    hc ic jc ⟨ha,hb⟩ ⟨ia,ib⟩ ⟨ja,jb⟩ h1 h2 hlow
  have hpr := Nat.mul_le_mul (show p ≤ L by omega) (show r ≤ L by omega)
  have hg := Nat.mul_le_mul_right (2^(H-d)) (show p*r+2*(p+r) ≤ L*L+2*L by omega)
  have hhi := w.suffixUpper
  omega


private theorem five {A : Nat → Nat} {Q : Nat}
    (ha : ∀ i, i < 5 → A i ≤ Q ∧ Q ≤ A i+1)
    (hn : ∀ i j k, i < j → j < k → k < 5 → A i = A j → A i = A k → False) : False := by
  have h0 := ha 0 (by decide)
  have h1 := ha 1 (by decide)
  have h2 := ha 2 (by decide)
  have h3 := ha 3 (by decide)
  have h4 := ha 4 (by decide)
  have n012 := hn 0 1 2 (by decide) (by decide) (by decide)
  have n013 := hn 0 1 3 (by decide) (by decide) (by decide)
  have n014 := hn 0 1 4 (by decide) (by decide) (by decide)
  have n023 := hn 0 2 3 (by decide) (by decide) (by decide)
  have n024 := hn 0 2 4 (by decide) (by decide) (by decide)
  have n034 := hn 0 3 4 (by decide) (by decide) (by decide)
  have n123 := hn 1 2 3 (by decide) (by decide) (by decide)
  have n124 := hn 1 2 4 (by decide) (by decide) (by decide)
  have n134 := hn 1 3 4 (by decide) (by decide) (by decide)
  have n234 := hn 2 3 4 (by decide) (by decide) (by decide)
  grind

theorem no_five {N L d H m q : Nat} (w : Window N L d H m q) (A : Nat → Nat)
    (ha : ∀ i, i < 5 → LongHit N L d H (A i))
    (hs : ∀ i j, i < j → j < 5 → A i+m ≤ A j) : False := by
  apply five (A := fun i => pref (A i) d) (Q := 2^d/N)
  · intro i hi
    exact two_codes w.positive (ha i hi).1 (ha i hi).2.1 w.narrow
  · intro i j k ij jk hk he hf
    exact no_three w (ha i (by omega)) (ha j (by omega)) (ha k hk)
      (hs i j ij (by omega)) (hs j k jk hk) he hf

/-- Six disjoint returns, all inside the window and with separated starts,
cannot all have length at most H. -/
theorem no_six {N L d H m q : Nat} (w : Window N L d H m q) (A g : Nat → Nat)
    (ha : ∀ i, i < 6 → N ≤ A i ∧ A i + g i ≤ N+L ∧
      1 ≤ g i ∧ g i ≤ H ∧ run (A i) 1 (g i) = 1)
    (hs : ∀ i j, i < j → j < 6 → A i+m ≤ A j ∧ A i+g i ≤ A j) : False := by
  have hn := w.positive
  have uniq : ∀ i j, i < 6 → j < 6 → g i < d → g j < d → i ≤ j → i = j := by
    intro i j hi hj gi gj hij
    by_cases he : i = j
    · exact he
    obtain ⟨ai,_,pi,_,ri⟩ := ha i hi
    obtain ⟨aj,bj,pj,_,rj⟩ := ha j hj
    have hg := separated (by omega) pi pj (hs i j (by omega) hj).2
      (Nat.le_of_lt gi) (Nat.le_of_lt gj) ri rj
    have hlow := Nat.mul_le_mul (show N ≤ A i+1 by omega) (show N ≤ A j+1 by omega)
    have hup := Nat.mul_le_mul_right (2^d) (show A j+g j-A i ≤ L+d by omega)
    rw [Nat.mul_comm (L+d)] at hup
    have hnr := w.narrow
    omega
  have skip : ∃ a, ∀ i, i < 6 → i ≠ a → d ≤ g i := by
    by_cases h : ∃ a, a < 6 ∧ g a < d
    · obtain ⟨a,ha',hga⟩ := h
      refine ⟨a, ?_⟩
      intro i hi hne
      apply Nat.le_of_not_gt
      intro hgi
      rcases Nat.le_total i a with he | he
      · exact hne (uniq i a hi ha' hgi hga he)
      · exact hne (uniq a i ha' hi hga hgi he).symm
    · exact ⟨6, fun i hi _ => Nat.le_of_not_gt (fun hg => h ⟨i,hi,hg⟩)⟩
  obtain ⟨a,hskip⟩ := skip
  let f := fun i : Nat => if i < a then i else i+1
  have hf : ∀ i, i < 5 → f i < 6 ∧ f i ≠ a := by
    intro i hi
    unfold f
    split <;> omega
  apply no_five w (fun i => A (f i))
  · intro i hi
    obtain ⟨hfi,hne⟩ := hf i hi
    obtain ⟨hlo,hhi,_,hH,hr⟩ := ha (f i) hfi
    exact ⟨hlo,by omega,g (f i),hskip _ hfi hne,hH,hr⟩
  · intro i j hij hj
    have hlt : f i < f j := by
      unfold f
      split <;> split <;> omega
    exact (hs _ _ hlt (hf j hj).1).1

end RumorH1.ReturnTriple
