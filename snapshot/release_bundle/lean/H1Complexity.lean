import H1SecondDiff

/-! A177356. Unique factors between repeated factors of one live trajectory. -/
namespace RumorH1.Complexity
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff

def word (t x i L : Nat) := bits (t+i) (run t x i) L
def dz (t x i j : Nat) : Int := (run t x j : Int) - (run t x i : Int)
def dt (i j : Nat) : Int := (j : Int) - (i : Int)

theorem affine {t x : Nat} (hx : x ≤ t) (i L : Nat) :
    (run t x (i+L) : Int) + (Cw (word t x i L) : Int) * ((t : Int)+i) +
      (Dw (word t x i L) : Int) = ((2^L : Nat) : Int) * (run t x i : Int) := by
  have he := run_affine (t+i) (run t x i) L (run_le_layer hx i)
  rw [← run_add] at he
  unfold word
  exact_mod_cast he

theorem diff {t x i j L : Nat} (hx : x ≤ t) (he : word t x i L = word t x j L) :
    dz t x (i+L) (j+L) =
      ((2^L : Nat) : Int) * dz t x i j - dt i j * (Cw (word t x i L) : Int) := by
  have ha := affine hx i L
  have hb := affine hx j L
  rw [← he] at hb
  unfold dz dt
  grind

private theorem product_bound {a b c d : Int}
    (ha : -c ≤ a ∧ a ≤ c) (hb : -d ≤ b ∧ b ≤ d) :
    -(c*d) ≤ a*b ∧ a*b ≤ c*d := by
  have hc : 0 ≤ c := by omega
  have hd : 0 ≤ d := by omega
  by_cases h : 0 ≤ a
  · have h1 := Int.mul_le_mul_of_nonneg_left hb.1 h
    have h2 := Int.mul_le_mul_of_nonneg_left hb.2 h
    have h3 := Int.mul_le_mul_of_nonneg_right ha.2 hd
    rw [Int.mul_neg] at h1
    omega
  · have h' : 0 ≤ -a := by omega
    have h1 := Int.mul_le_mul_of_nonneg_left hb.1 h'
    have h2 := Int.mul_le_mul_of_nonneg_left hb.2 h'
    have h3 := Int.mul_le_mul_of_nonneg_right (show -a ≤ c by omega) hd
    simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg] at h1 h2 h3
    omega

theorem small_multiple {m z w : Int} (hm : 0 < m) (he : m*z = w)
    (hw : -m < w ∧ w < m) : z = 0 := by
  rcases Int.lt_trichotomy z 0 with h|h|h
  · have hh := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (by omega : 0 ≤ m)
    rw [Int.mul_neg,Int.mul_one] at hh
    omega
  · exact h
  · have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (by omega : 0 ≤ m)
    rw [Int.mul_one] at hh
    omega

/-- Three equal factors force integer collinearity. No ordering of the
three starting indices is needed, and the anchor may be the middle one. -/
theorem collinear {t x i j l N L : Nat} (hx : x ≤ t)
    (hi : i ≤ N) (hj : j ≤ N) (hl : l ≤ N)
    (hsize : 2*(N*(t+N+L)) < 2^L)
    (h1 : word t x i L = word t x j L) (h2 : word t x i L = word t x l L) :
    dt i j * dz t x i l = dt i l * dz t x i j := by
  have ha := diff hx h1
  have hb := diff hx h2
  have hbd : ∀ a b, a ≤ N → b ≤ N →
      -((t : Int)+N+L) ≤ dz t x (a+L) (b+L) ∧
       dz t x (a+L) (b+L) ≤ ((t : Int)+N+L) := by
    intro a b hna hnb
    have := run_le_layer hx (a+L)
    have := run_le_layer hx (b+L)
    unfold dz; omega
  have hc := product_bound (a := dt i j) (c := (N : Int))
    (by unfold dt; omega) (hbd i l hi hl)
  have hd := product_bound (a := dt i l) (c := (N : Int))
    (by unfold dt; omega) (hbd i j hi hj)
  have hs : 2*((N : Int)*((t : Int)+N+L)) < ((2^L : Nat) : Int) := by
    exact_mod_cast hsize
  have hz := small_multiple (m := ((2^L : Nat) : Int))
    (z := dt i j * dz t x i l - dt i l * dz t x i j)
    (w := dt i j * dz t x (i+L) (l+L) - dt i l * dz t x (i+L) (j+L))
    (by exact_mod_cast Nat.two_pow_pos L) (by grind) (by omega)
  omega


def Alone (t x N L i : Nat) : Prop :=
  ∀ j, j < N → word t x i L = word t x j L → i = j

def predicted (t x i j d : Nat) : Int :=
  ((2^d : Nat) : Int) * dz t x i j - dt i j * (Cw (word t x i d) : Int)

theorem predicted_step (t x i j d : Nat) :
    predicted t x i j (d+1) =
      2*predicted t x i j d - dt i j * (Cw (word t x (i+d) 1) : Int) := by
  have he : word t x i (d+1) = word t x i d ++ word t x (i+d) 1 := by
    unfold word
    rw [bits_append _ _ d 1,← run_add,Nat.add_assoc]
  have hl : (word t x (i+d) 1).length = 1 := bits_length _ _ _
  unfold predicted
  rw [he,Cw_append,hl,Nat.pow_one,Nat.pow_succ]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

private theorem suffix_one {t x a b L : Nat}
    (he : word t x a (L+1) = word t x b (L+1)) :
    word t x (a+1) L = word t x (b+1) L := by
  unfold word at *
  rw [Nat.add_comm L 1,bits_append _ _ 1 L,bits_append (t+b) _ 1 L,
      ← run_add,← run_add, Nat.add_assoc t a 1,Nat.add_assoc t b 1] at he
  simp only [bits,List.cons_append,List.nil_append,List.cons.injEq] at he
  exact he.2

private theorem propagate_step {t x i j a b c N L d : Nat} (hx : x ≤ t)
    (ha : a < N) (hb : b < N) (hc : c ≤ N) (hne : a ≠ b)
    (hsize : 2*(N*(t+N+L)) < 2^L)
    (hab : word t x a (L+1) = word t x b (L+1))
    (hac : word t x (a+1) L = word t x c L) (had : a = i+d)
    (hprev : dt i j * dz t x a b = dt a b * predicted t x i j d) :
    dt i j * dz t x (a+1) c = dt (a+1) c * predicted t x i j (d+1) := by
  have hcol := collinear hx (show a+1 ≤ N by omega) (show b+1 ≤ N by omega)
    hc hsize (suffix_one hab) hac
  have hbit : word t x a 1 = word t x b 1 := bits_prefix_eq (by omega) hab
  have hstep := diff hx hbit
  rw [show ((2^1 : Nat) : Int) = 2 by decide] at hstep
  rw [show dt (a+1) (b+1) = dt a b by unfold dt; omega] at hcol
  have hn : dt a b ≠ 0 := by unfold dt; omega
  rw [predicted_step,← had]
  apply Int.eq_of_mul_eq_mul_left hn
  grind

/-- The slope is transported along a run of repeated windows even if the
matched position changes at every step. -/
theorem transport {t x N L i j d : Nat} (hx : x ≤ t)
    (hj : j < N) (hi : i+d < N) (hsize : 2*(N*(t+N+L)) < 2^L)
    (hstart : word t x i L = word t x j L)
    (hm : ∀ a, i ≤ a → a < i+d → ¬ Alone t x N (L+1) a) :
    ∀ c, c ≤ N → word t x (i+d) L = word t x c L →
      dt i j * dz t x (i+d) c = dt (i+d) c * predicted t x i j d := by
  induction d with
  | zero =>
    intro c hc he
    have h := collinear hx (by omega : i ≤ N) (by omega : j ≤ N) hc hsize hstart he
    simpa [predicted,word,bits,Cw] using h
  | succ d ih =>
    intro c hc he
    have hrep := hm (i+d) (by omega) (by omega)
    have hex : ∃ b, b < N ∧ i+d ≠ b ∧ word t x (i+d) (L+1) = word t x b (L+1) := by
      apply Classical.byContradiction
      intro hn
      apply hrep
      intro b hb hw
      exact Classical.byContradiction (fun hne => hn ⟨b,hb,hne,hw⟩)
    obtain ⟨b,hb,hne,hw⟩ := hex
    have hprior := ih (by omega) (fun a h1 h2 => hm a h1 (by omega))
      b (by omega) (bits_prefix_eq (by omega) hw)
    exact propagate_step (a := i+d) hx (by omega) hb hc hne hsize hw he rfl hprior

theorem predicted_ne {t x i p : Nat} (hx : x ≤ t)
    (hp : 1 ≤ p) (hlive : 1 ≤ run t x i) :
    predicted t x i (i+p) p ≠ dz t x i (i+p) := by
  intro he
  have hn := ew_ne_zero_of_bits hlive (run_le_layer hx i) hp
  have hA := affine hx i p
  have hh : (hval p : Int) + 1 = ((2^p : Nat) : Int) := by
    have hh' : hval p + 1 = 2^p := by
      unfold hval
      have := Nat.two_pow_pos p
      omega
    exact_mod_cast hh'
  unfold predicted at he
  rw [show dt i (i+p) = (p : Int) by unfold dt; omega] at he
  apply hn
  change ew (word t x i p) (t+i) (run t x i) = 0
  have hlen : (word t x i p).length = p := bits_length _ _ _
  simp only [ew,hlen,Int.natCast_add]
  unfold dz at he
  grind

/-- Equal long windows on a live orbit have a globally unique window
strictly between them. Uniqueness is within the N observed starts. -/
theorem separating_word {t x i j N L : Nat} (hx : x ≤ t)
    (hpos : 1 ≤ run t x i) (hij : i < j) (hj : j < N)
    (hsize : 2*(N*(t+N+L)) < 2^L)
    (hw : word t x i (L+1) = word t x j (L+1)) :
    ∃ a, i < a ∧ a < j ∧ Alone t x N (L+1) a := by
  apply Classical.byContradiction
  intro hn
  let p := j-i
  have hpe : i+p = j := by unfold p; omega
  have hm : ∀ a, i ≤ a → a < i+p → ¬ Alone t x N (L+1) a := by
    intro a ha hb h
    by_cases he : a = i
    · subst a; have := h j hj hw; omega
    · exact hn ⟨a,by omega,by omega,h⟩
  have he : word t x i L = word t x j L := bits_prefix_eq (by omega) hw
  have ht := transport hx hj (by omega : i+p < N) hsize he hm i (by omega)
    (by rw [hpe,he])
  rw [hpe,show dt j i = -dt i j by unfold dt; omega,
    show dz t x j i = -dz t x i j by unfold dz; omega] at ht
  apply predicted_ne hx (by unfold p; omega : 1 ≤ p) hpos
  rw [hpe]
  apply Int.eq_of_mul_eq_mul_left (by unfold dt; omega : dt i j ≠ 0)
  grind


/-! Finite counting. An arbitrary list covering the observed words suffices. -/
theorem list_collision (xs : List (List Nat)) (f : Nat → List Nat)
    (hf : ∀ i ≤ xs.length, f i ∈ xs) :
    ∃ i j, i < j ∧ j ≤ xs.length ∧ f i = f j := by
  obtain ⟨i,j,hi,hj,he⟩ := pigeonhole_nat xs.length (fun k => xs.idxOf (f k))
    (fun k hk => List.idxOf_lt_length_of_mem (hf k hk))
  have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hf i (by omega)))
  have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hf j hj))
  simp only [he] at h1
  exact ⟨i,j,hi,hj,h1.symm.trans h2⟩

private theorem filter_total (p : List Nat → Bool) (xs : List (List Nat)) :
    (xs.filter p).length + (xs.filter (fun a => !(p a))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

theorem count_by_type {t x N L : Nat} (hx : x ≤ t)
    (hpos : ∀ i, i < N → 1 ≤ run t x i) (hsize : 2*(N*(t+N+L)) < 2^L)
    (us rs : List (List Nat))
    (hu : ∀ i, i < N → Alone t x N (L+1) i → word t x i (L+1) ∈ us)
    (hr : ∀ i, i < N → ¬ Alone t x N (L+1) i → word t x i (L+1) ∈ rs) :
    N < (us.length+1)*(rs.length+1) := by
  apply Nat.lt_of_not_ge
  intro hn
  let b := rs.length+1
  have hchunk : ∀ a, a+b ≤ N → ∃ i, a ≤ i ∧ i < a+b ∧ Alone t x N (L+1) i := by
    intro a ha
    apply Classical.byContradiction
    intro he
    have hf : ∀ i ≤ rs.length, word t x (a+i) (L+1) ∈ rs := by
      intro i hi
      apply hr _ (by unfold b at ha; omega)
      exact fun h => he ⟨a+i,by omega,by unfold b; omega,h⟩
    obtain ⟨i,j,hij,hj,hw⟩ := list_collision rs (fun k => word t x (a+k) (L+1)) hf
    have hjn : a+j < N := by unfold b at ha; omega
    obtain ⟨l,h1,h2,hl⟩ := separating_word hx (hpos (a+i) (by omega))
      (by omega : a+i < a+j) hjn hsize hw
    exact he ⟨l,by omega,by unfold b; omega,hl⟩
  have hend : ∀ k ≤ us.length, k*b+b ≤ N := by
    intro k hk
    rw [← Nat.succ_mul]
    exact Nat.le_trans (Nat.mul_le_mul_right b (Nat.succ_le_succ hk)) hn
  have sel : ∀ k, ∃ i, k ≤ us.length →
      k*b ≤ i ∧ i < k*b+b ∧ Alone t x N (L+1) i := by
    intro k
    by_cases h : k ≤ us.length
    · obtain ⟨i,hi⟩ := hchunk _ (hend k h)
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun hk => False.elim (h hk)⟩
  let f := fun k => Classical.choose (sel k)
  have hsel : ∀ k ≤ us.length, k*b ≤ f k ∧ f k < k*b+b ∧
      Alone t x N (L+1) (f k) := fun k hk => Classical.choose_spec (sel k) hk
  have hfn : ∀ k ≤ us.length, f k < N :=
    fun k hk => Nat.lt_of_lt_of_le (hsel k hk).2.1 (hend k hk)
  obtain ⟨i,j,hij,hj,he⟩ := list_collision us (fun k => word t x (f k) (L+1))
    (fun k hk => hu _ (hfn k hk) (hsel k hk).2.2)
  have hi : i ≤ us.length := by omega
  have hi' := hsel i hi
  have hj' := hsel j hj
  have heq := hi'.2.2 _ (hfn j hj) he
  have hle := Nat.mul_le_mul_right b hij
  rw [Nat.succ_mul] at hle
  omega

theorem complexity_bound {t x N L : Nat} (hx : x ≤ t)
    (hpos : ∀ i, i < N → 1 ≤ run t x i) (hsize : 2*(N*(t+N+L)) < 2^L)
    (xs : List (List Nat)) (hcover : ∀ i, i < N → word t x i (L+1) ∈ xs) :
    4*N < (xs.length+2)^2 := by
  classical
  let U := fun w => ∃ i, i < N ∧ Alone t x N (L+1) i ∧ w = word t x i (L+1)
  let p := fun w => decide (U w)
  let us := xs.filter p
  let rs := xs.filter (fun a => !(p a))
  have hu : ∀ i, i < N → Alone t x N (L+1) i → word t x i (L+1) ∈ us := by
    intro i hi ha
    exact List.mem_filter.mpr ⟨hcover i hi,decide_eq_true (show U _ from ⟨i,hi,ha,rfl⟩)⟩
  have hr : ∀ i, i < N → ¬ Alone t x N (L+1) i → word t x i (L+1) ∈ rs := by
    intro i hi hn
    have h : ¬ U (word t x i (L+1)) := by
      rintro ⟨j,_,hj,hj'⟩
      have he := hj _ hi hj'.symm
      exact hn (he ▸ hj)
    exact List.mem_filter.mpr ⟨hcover i hi,by simp [p,h]⟩
  have hlt := count_by_type hx hpos hsize us rs hu hr
  have hlen : us.length + rs.length = xs.length := filter_total p xs
  have hsq : 4*((us.length+1)*(rs.length+1)) ≤ (us.length + rs.length + 2)^2 := by
    rcases Nat.le_total us.length rs.length with h|h
    · have he : rs.length = us.length+(rs.length-us.length) := by omega
      generalize rs.length-us.length = u at he
      rw [he]
      have : 0 ≤ u*u := Nat.zero_le _
      grind
    · have he : us.length = rs.length+(us.length-rs.length) := by omega
      generalize us.length-rs.length = u at he
      rw [he]
      have : 0 ≤ u*u := Nat.zero_le _
      grind
  rw [hlen] at hsq
  omega

def dictionary (t x N l : Nat) :=
  ((List.range N).map (fun i => word t x i l)).eraseDups

theorem dictionary_bound {t x N L : Nat} (hx : x ≤ t)
    (hpos : ∀ i, i < N → 1 ≤ run t x i) (hsize : 2*(N*(t+N+L)) < 2^L) :
    4*N < ((dictionary t x N (L+1)).length+2)^2 := by
  apply complexity_bound hx hpos hsize
  intro i hi
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)

end RumorH1.Complexity
