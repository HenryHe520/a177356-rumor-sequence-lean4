import H1Entropy

/-! Recover a long word from a short word and an upper bound on a matching gap. -/
namespace RumorH1.Spacing
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity RumorH1.Slope RumorH1.Entropy

private theorem cross_bound {p q a b : Int} (ha : 0 < a ∧ a < p)
    (hb : 0 < b ∧ b < q) :
    -(p*q) < q*a-p*b ∧ q*a-p*b < p*q := by
  have hp : 0 < p := by omega
  have hq : 0 < q := by omega
  have h1 := Int.mul_pos hp hb.1
  have h2 := Int.mul_pos hq ha.1
  have h3 := Int.mul_lt_mul_of_pos_left ha.2 hq
  have h4 := Int.mul_lt_mul_of_pos_left hb.2 hp
  rw [Int.mul_comm q p] at h3
  omega

variable {t x N L i j a b s d : Nat}

theorem recover (h : Segment t x N L i j s) (g : Segment t x N L a b s)
    (hd : d < s) (hl : L+1 < s) (hq : (j-i)*(b-a) ≤ 2^d)
    (he : word t x i d = word t x a d) :
    word t x i (L+1) = word t x a (L+1) := by
  have hj := h.order
  have hb := g.order
  have hp : 0 < dt i j := by unfold dt; omega
  have hr : 0 < dt a b := by unfold dt; omega
  have hpp := Int.mul_pos hp hr
  have hle : dt i j * dt a b ≤ ((2^d : Nat) : Int) := by
    rw [show dt i j = ((j-i : Nat) : Int) by unfold dt; omega,
        show dt a b = ((b-a : Nat) : Int) by unfold dt; omega]
    exact_mod_cast hq
  have hu := cross_bound (interior h hd) (interior g hd)
  have hv := cross_bound (interior h hl) (interior g hl)
  have hdet := small_multiple (show 0 < ((2^d : Nat) : Int) by omega)
    (z := dt a b * dz t x i j - dt i j * dz t x a b)
    (w := dt a b * predicted t x i j d - dt i j * predicted t x a b d)
    (by unfold predicted; rw [he]; grind) (by omega)
  have hc := small_multiple hpp
    (z := (Cw (word t x a (L+1)) : Int) - (Cw (word t x i (L+1)) : Int))
    (w := dt a b * predicted t x i j (L+1) - dt i j * predicted t x a b (L+1))
    (by
      have hz := congrArg (fun z : Int => ((2^(L+1) : Nat) : Int)*z) hdet
      unfold predicted
      grind) hv
  apply Cw_inj
  · unfold word; rw [bits_length,bits_length]
  · exact bits_mem (run_le_layer h.valid _) _
  · exact bits_mem (run_le_layer h.valid _) _
  · omega

def Fits (P : Nat → Prop) (n : Nat) : Prop :=
  ∃ f : Nat → Nat, (∀ i, P i → f i < n) ∧
    ∀ i j, P i → P j → i < j → f i ≠ f j

theorem fits_mono {P R : Nat → Prop} {m n : Nat} (h : Fits P m)
    (hsub : ∀ i, R i → P i) (hm : m ≤ n) : Fits R n := by
  obtain ⟨f,hf,hi⟩ := h
  exact ⟨f,fun i r => Nat.lt_of_lt_of_le (hf i (hsub i r)) hm,
    fun i j r s => hi i j (hsub i r) (hsub j s)⟩

theorem fits_split {P R T : Nat → Prop} {m n : Nat}
    (a1 : Fits P m) (a2 : Fits R n) (h : ∀ i, T i → P i ∨ R i) :
    Fits T (m+n) := by
  classical
  obtain ⟨f,hf,hi⟩ := a1
  obtain ⟨g,hg,hj⟩ := a2
  refine ⟨fun i => if P i then f i else m+g i,?_,?_⟩
  · intro i ht
    dsimp only
    split
    · rename_i hp; have := hf i hp; omega
    · rename_i hn; have := hg i ((h i ht).resolve_left hn); omega
  · intro i j ht hu hij
    by_cases hp : P i
    · have hfi := hf i hp
      by_cases hq : P j
      · simpa [hp,hq] using hi i j hp hq hij
      · simp only [if_pos hp,if_neg hq]; omega
    · by_cases hq : P j
      · have hfj := hf j hq; simp only [if_neg hp,if_pos hq]; omega
      · simpa [hp,hq] using hj i j ((h i ht).resolve_left hp) ((h j hu).resolve_left hq) hij

theorem fits_tag {P : Nat → Prop} {m n : Nat}
    (tag : Nat → Nat) (w : Nat → List Nat) (xs : List (List Nat))
    (hl : xs.length ≤ n)
    (ht : ∀ i, P i → tag i < m) (hw : ∀ i, P i → w i ∈ xs)
    (hi : ∀ i j, P i → P j → i < j → tag i = tag j → w i = w j → False) :
    Fits P (m*n) := by
  let k := fun i => xs.idxOf (w i)
  have hk : ∀ i, P i → k i < n := fun i p =>
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem (hw i p)) hl
  have hb : ∀ i, P i → tag i*n+k i < (tag i+1)*n := by
    intro i p; rw [Nat.succ_mul]; have := hk i p; omega
  refine ⟨fun i => tag i*n+k i,fun i p =>
    Nat.lt_of_lt_of_le (hb i p) (Nat.mul_le_mul_right n (ht i p)),?_⟩
  intro i j p q hij he
  dsimp only at he
  have h1 := hb i p
  have h2 := hb j q
  rw [Nat.succ_mul] at h1 h2
  have hh : tag i = tag j := by
    rcases Nat.lt_trichotomy (tag i) (tag j) with h|h|h
    · have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right n h; rw [Nat.succ_mul] at this; omega
  rw [hh] at he
  have he' : xs.idxOf (w i) = xs.idxOf (w j) := by change k i = k j; omega
  have h3 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hw i p))
  have h4 := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hw j q))
  simp only [he'] at h3
  exact hi i j p q hij hh (h3.symm.trans h4)


def Next (t x N L i Q : Nat) : Prop :=
  ∃ j, i < j ∧ j < N ∧ j ≤ i+Q ∧ word t x i (L+1) = word t x j (L+1)

def Good (t x N L s i : Nat) : Prop :=
  i+s ≤ N ∧ ∀ a, i ≤ a → a < i+s → Next t x N L a N

def Near (t x N L s Q i : Nat) : Prop :=
  Good t x N L s i ∧ Next t x N L i Q

structure Data (t x N L s : Nat) : Prop where
  valid : x ≤ t
  live : ∀ i, i < N → 1 ≤ run t x i
  large : 2*(N*(t+N+L)) < 2^L
  margin : (t+N+L+1)^2 < 2^L
  span : L+1 < s

theorem no_near (h : Data t x N L s) {Q : Nat} (hq : Q ≤ s) :
    Fits (Near t x N L s Q) 0 := by
  have hn : ∀ i, Near t x N L s Q i → False := by
    rintro i ⟨g,j,hj,hj',hgap,hw⟩
    obtain ⟨a,ha,hb,hu⟩ := separating_word h.valid (h.live i (by omega)) hj hj' h.large hw
    obtain ⟨c,hc,hc',_,he⟩ := g.2 a (by omega) (by omega)
    have := hu c hc' he; omega
  exact ⟨fun _ => 0,fun i r => (hn i r).elim,fun i _ r => (hn i r).elim⟩

private theorem to_segment (h : Data t x N L s) (g : Good t x N L s i)
    (ho : i < j) (hj : j < N) (he : word t x i (L+1) = word t x j (L+1)) :
    Segment t x N L i j s := by
  refine ⟨h.valid,h.live,h.large,h.margin,ho,hj,g.1,bits_prefix_eq (by omega) he,?_⟩
  intro a ha hb hu
  obtain ⟨c,hc,hc',_,hw⟩ := g.2 a ha hb
  have := hu c hc' hw; omega

/-- Bound the starts whose next equal word lies in a given distance band. -/
theorem band (h : Data t x N L s) {P Q B C : Nat}
    (hp : 0 < P) (hn : N ≤ B*P) (hd : d < s) (hq : Q*Q ≤ 2^d)
    {xs : List (List Nat)} (hc : Cover t x d xs) (hl : xs.length ≤ C) :
    Fits (fun i => Near t x N L s Q i ∧ ¬ Next t x N L i P) (B*C) := by
  apply fits_tag (fun i => i/P) (fun i => word t x i d) xs hl
  · intro i hi
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    obtain ⟨_,j,hj,hj',_⟩ := hi.1
    omega
  · exact fun i _ => hc i
  · rintro i a ⟨⟨g,j,ho,hj,hg,he⟩,hne⟩ ⟨⟨g',b,ho',hb,hg',he'⟩,_⟩ hia hdiv hw
    have ht := recover (to_segment h g ho hj he) (to_segment h g' ho' hb he')
      hd h.span (Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) hq) hw
    apply hne
    refine ⟨a,hia,by omega,?_,ht⟩
    have h1 := Nat.div_add_mod i P
    have h2 := Nat.div_add_mod a P
    have h3 := Nat.mod_lt a hp
    rw [hdiv] at h1
    omega

/-- An exceptional start is in the last s positions or can be encoded
by an offset and the last occurrence of a long word. -/
theorem exceptional {C : Nat} {xs : List (List Nat)} (hc : Cover t x (L+1) xs)
    (hl : xs.length ≤ C) :
    Fits (fun i => i < N ∧ ¬ Good t x N L s i) (s+s*C) := by
  let E := fun i => ∃ k, k < s ∧ i+k < N ∧ ¬ Next t x N L (i+k) N
  have h1 : Fits (fun i => i < N ∧ N < i+s) s := by
    refine ⟨fun i => N-i,?_,?_⟩
    · intro i hi; dsimp only; omega
    · intro i j hi hj hij; dsimp only; omega
  have h2 : Fits E (s*C) := by
    have hsel : ∀ i, ∃ k, E i → k < s ∧ i+k < N ∧ ¬ Next t x N L (i+k) N := by
      intro i
      by_cases he : E i
      · obtain ⟨k,hk⟩ := he; exact ⟨k,fun _ => hk⟩
      · exact ⟨0,fun h => (he h).elim⟩
    let f := fun i => Classical.choose (hsel i)
    have hf : ∀ i, E i → f i < s ∧ i+f i < N ∧ ¬ Next t x N L (i+f i) N :=
      fun i => Classical.choose_spec (hsel i)
    apply fits_tag f (fun i => word t x (i+f i) (L+1)) xs hl
      (fun i hi => (hf i hi).1) (fun i _ => hc _)
    intro i j hi hj hij he hw
    have := (hf j hj).2.1
    exact (hf i hi).2.2 ⟨j+f j,by omega,by omega,by omega,hw⟩
  apply fits_split h1 h2
  rintro i ⟨hi,hg⟩
  by_cases h : N < i+s
  · exact Or.inl ⟨hi,h⟩
  right
  apply Classical.byContradiction
  intro he
  apply hg
  refine ⟨by omega,?_⟩
  intro a ha hb
  apply Classical.byContradiction
  intro hn
  apply he
  refine ⟨a-i,by omega,by omega,?_⟩
  rwa [show i+(a-i) = a by omega]

end RumorH1.Spacing
