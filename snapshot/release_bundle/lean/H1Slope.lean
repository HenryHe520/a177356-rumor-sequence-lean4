import H1Complexity
import H1ReturnGap
namespace RumorH1.Slope
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff RumorH1.Complexity

private theorem margins {t x N L a : Nat} (hx : x ≤ t) (ha : a ≤ N)
    (hp : 1 ≤ run t x a) (hs : (t+N+L+1)^2 < 2^L) :
    t+N+L < Cw (word t x a L) ∧ Cw (word t x a L) + (t+N+L) < 2^L := by
  let H := t+N+L
  let C := Cw (word t x a L)
  have he : run t x (a+L) + C*(t+a) + Dw (word t x a L) = 2^L*run t x a := by
    rw [run_add]; exact run_affine _ _ _ (run_le_layer hx a)
  obtain ⟨hlo,hup⟩ := RumorH1.ReturnGap.weight_sandwich (word t x a L)
  rw [show (word t x a L).length = L from bits_length _ _ _] at hup
  change C ≤ _ at hlo
  change _ ≤ L*C at hup
  have h0 : 2^L ≤ 2^L*run t x a := by simpa using Nat.mul_le_mul_left (2^L) hp
  have h1 := Nat.mul_le_mul_left (2^L) (run_le_layer hx a)
  have h2 := run_le_layer hx (a+L)
  rw [Nat.pow_two] at hs
  change H < C ∧ C+H < 2^L
  constructor
  · apply Nat.lt_of_not_ge; intro h
    have h3 := Nat.mul_le_mul (show t+a+L ≤ H+1 by unfold H; omega)
      (show C+1 ≤ H+1 by omega)
    unfold H at *
    rw [Nat.mul_succ,Nat.add_mul,Nat.mul_comm (t+a)] at h3
    omega
  · apply Nat.lt_of_not_ge; intro h
    have h3 := Nat.mul_le_mul_right (t+a+1) h
    have h4 := Nat.mul_le_mul (show H ≤ H+1 by omega) (show t+a+1 ≤ H+1 by unfold H; omega)
    rw [Nat.add_mul,Nat.mul_succ C,Nat.mul_succ (2^L)] at h3
    unfold H at *
    omega

theorem slope_between {t x N L a b : Nat} (hx : x ≤ t)
    (ha : a < b) (hb : b ≤ N) (hp : 1 ≤ run t x a)
    (hs : (t+N+L+1)^2 < 2^L) (he : word t x a L = word t x b L) :
    0 < dz t x a b ∧ dz t x a b < dt a b := by
  have hm := margins hx (by omega : a ≤ N) hp hs
  have hd := diff hx he
  have hu : -((t : Int)+N+L) ≤ dz t x (a+L) (b+L) ∧
      dz t x (a+L) (b+L) ≤ ((t : Int)+N+L) := by
    have := run_le_layer hx (a+L)
    have := run_le_layer hx (b+L)
    unfold dz; omega
  have ht : 1 ≤ dt a b := by unfold dt; omega
  have hP : 0 ≤ ((2^L : Nat) : Int) := by omega
  constructor
  · apply Int.lt_of_not_ge; intro h
    have h1 := Int.mul_nonpos_of_nonneg_of_nonpos hP h
    have h2 := Int.mul_le_mul_of_nonneg_right ht (by omega : 0 ≤ (Cw (word t x a L) : Int))
    rw [Int.one_mul] at h2
    omega
  · apply Int.lt_of_not_ge; intro h
    have h1 := Int.mul_le_mul_of_nonneg_left h hP
    have h2 := Int.mul_le_mul_of_nonneg_right ht
      (show 0 ≤ ((2^L : Nat) : Int) - (Cw (word t x a L) : Int) by omega)
    rw [Int.one_mul,Int.mul_sub,Int.mul_comm (dt a b) ((2^L : Nat) : Int)] at h2
    omega

private theorem transfer_lt {p u v y : Int} (hp : 0 < p)
    (h : 0 < v ∧ v < u) (he : p*v = u*y) : 0 < y ∧ y < p := by
  have hu : 0 < u := by omega
  have hh := Int.mul_pos hp h.1
  have hl := Int.mul_lt_mul_of_pos_left h.2 hp
  rw [he] at hh hl
  rw [Int.mul_comm p u] at hl
  exact ⟨Int.pos_of_mul_pos_right hh (by omega),Int.lt_of_mul_lt_mul_left hl (by omega)⟩


theorem predicted_add (t x i j a d : Nat) :
    predicted t x i j (a+d) = ((2^d : Nat) : Int) * predicted t x i j a -
      dt i j * (Cw (word t x (i+a) d) : Int) := by
  have he : word t x i (a+d) = word t x i a ++ word t x (i+a) d := by
    unfold word
    rw [bits_append _ _ a d,← run_add,Nat.add_assoc]
  have hl : (word t x (i+a) d).length = d := bits_length _ _ _
  unfold predicted
  rw [he,Cw_append,hl,Nat.pow_add]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

structure Segment (t x N L i j n : Nat) : Prop where
  valid : x ≤ t
  live : ∀ a, a < N → 1 ≤ run t x a
  large : 2*(N*(t+N+L)) < 2^L
  margin : (t+N+L+1)^2 < 2^L
  order : i < j
  right : j < N
  len : i+n ≤ N
  start : word t x i L = word t x j L
  rep : ∀ a, i ≤ a → a < i+n → ¬ Alone t x N (L+1) a

variable {t x N L i j n : Nat}

theorem interior (h : Segment t x N L i j n) {k : Nat} (hk : k < n) :
    0 < predicted t x i j k ∧ predicted t x i j k < dt i j := by
  have hn := h.len
  have hp : 0 < dt i j := by have := h.order; unfold dt; omega
  have hr := h.rep (i+k) (by omega) (by omega)
  have hex : ∃ c, c < N ∧ i+k ≠ c ∧ word t x (i+k) (L+1) = word t x c (L+1) := by
    apply Classical.byContradiction
    intro hne
    apply hr
    intro c hc hw
    exact Classical.byContradiction (fun hu => hne ⟨c,hc,hu,hw⟩)
  obtain ⟨c,hc,hne,hw⟩ := hex
  have he : word t x (i+k) L = word t x c L := bits_prefix_eq (by omega) hw
  have ht := transport h.valid h.right (by omega : i+k < N) h.large h.start
    (fun a ha hb => h.rep a ha (by omega)) c (by omega) he
  rcases Nat.lt_or_gt_of_ne hne with hlt|hlt
  · exact transfer_lt hp (slope_between h.valid hlt (by omega) (h.live _ (by omega)) h.margin he) ht
  · apply transfer_lt hp (slope_between h.valid hlt (by omega) (h.live _ hc) h.margin he.symm)
    rw [show dt c (i+k) = -dt (i+k) c by unfold dt; omega,
        show dz t x c (i+k) = -dz t x (i+k) c by unfold dz; omega,
        Int.mul_neg, Int.neg_mul,ht]

theorem predict_inj (h : Segment t x N L i j n) {a b : Nat}
    (hab : a < b) (hb : b+L < n) :
    predicted t x i j a ≠ predicted t x i j b := by
  intro he
  have hp : 0 < dt i j := by have := h.order; unfold dt; omega
  have ha' := interior h (by omega : a+L < n)
  have hb' := interior h hb
  have hu := predicted_add t x i j a L
  have hv := predicted_add t x i j b L
  have hc := small_multiple hp
    (z := (Cw (word t x (i+a) L) : Int) - (Cw (word t x (i+b) L) : Int))
    (w := predicted t x i j (b+L) - predicted t x i j (a+L))
    (by rw [Int.mul_sub,hu,hv,he]; omega) (by omega)
  have hw : word t x (i+a) L = word t x (i+b) L := by
    apply Cw_inj
    · unfold word; rw [bits_length,bits_length]
    · exact bits_mem (run_le_layer h.valid _) _
    · exact bits_mem (run_le_layer h.valid _) _
    · omega
  have hn := h.len
  have ht := transport h.valid h.right (by omega : i+a < N) h.large h.start
    (fun l hl hl' => h.rep l hl (by omega)) (i+b) (by omega) hw
  let p := b-a
  have hpe : a+p = b := by unfold p; omega
  have hu' := predicted_add t x i j a p
  rw [hpe,← he] at hu'
  apply predicted_ne h.valid (by unfold p; omega : 1 ≤ p) (h.live (i+a) (by omega))
  apply Int.eq_of_mul_eq_mul_left (show dt i j ≠ 0 by omega)
  unfold predicted
  rw [Nat.add_assoc i a p,hpe]
  grind

theorem distinct_short (h : Segment t x N L i j n) {a b d : Nat}
    (hab : a < b) (hb : b+L < n) (hd : d ≤ L) (hg : j ≤ i+2^d) :
    word t x (i+a) d ≠ word t x (i+b) d := by
  intro he
  have ha' := interior h (by omega : a+d < n)
  have hb' := interior h (by omega : b+d < n)
  have hu := predicted_add t x i j a d
  have hv := predicted_add t x i j b d
  have hh : dt i j ≤ ((2^d : Nat) : Int) := by unfold dt; omega
  have hc := small_multiple (by exact_mod_cast Nat.two_pow_pos d : 0 < ((2^d : Nat) : Int))
    (z := predicted t x i j a - predicted t x i j b)
    (w := predicted t x i j (a+d) - predicted t x i j (b+d))
    (by rw [Int.mul_sub,hu,hv,he]; omega) (by omega)
  apply predict_inj h hab hb
  omega


private def codes (xs : List (List Nat)) (r : List Nat) :=
  r.flatMap (fun k => xs.map (fun w => k::w))

private theorem code_count (xs : List (List Nat)) (r : List Nat) :
    (codes xs r).length = r.length * xs.length := by
  unfold codes
  induction r with
  | nil => simp
  | cons k r ih => simp [ih,Nat.succ_mul,Nat.add_comm]

/-- Two-scale counting for a finite prefix. Each close repeat must be
followed promptly by a unique long word. -/
theorem two_scales {d : Nat} (hx : x ≤ t)
    (hp : ∀ a, a < N → 1 ≤ run t x a)
    (hl : 2*(N*(t+N+L)) < 2^L) (hm : (t+N+L+1)^2 < 2^L)
    (hd : d ≤ L) (xs ys : List (List Nat))
    (hxs : ∀ a, a < N → word t x a (L+1) ∈ xs)
    (hys : ∀ a, a < N → word t x a d ∈ ys) :
    let s := ys.length + L + 1
    N ≤ s + (s + N / 2^d + 1)*xs.length := by
  intro s
  let Q := 2^d
  let B := s + N / Q + 1
  let cs := codes xs (List.range B)
  have hc : cs.length = B*xs.length := by
    unfold cs; rw [code_count,List.length_range]
  apply Nat.le_of_not_gt
  intro hn
  have hn' : s+cs.length < N := by rw [hc]; exact hn
  let U := fun a => Alone t x N (L+1) a
  let tag := fun a k => (k < s ∧ U (a+k)) ∨
    (k = s+a/Q ∧ ∀ l, l < s → ¬ U (a+l))
  have hex : ∀ a, ∃ k, tag a k := by
    intro a
    by_cases h : ∃ k, k < s ∧ U (a+k)
    · obtain ⟨k,hk⟩ := h; exact ⟨k,Or.inl hk⟩
    · exact ⟨s+a/Q,Or.inr ⟨rfl,fun l hl hu => h ⟨l,hl,hu⟩⟩⟩
  let f := fun a => Classical.choose (hex a)
  have hf : ∀ a, tag a (f a) := fun a => Classical.choose_spec (hex a)
  let w := fun a k => if k < s then word t x (a+k) (L+1) else word t x a (L+1)
  have hmem : ∀ a ≤ cs.length, f a :: w a (f a) ∈ cs := by
    intro a ha
    apply List.mem_flatMap.mpr
    refine ⟨f a,List.mem_range.mpr ?_,List.mem_map.mpr ⟨w a (f a),?_,rfl⟩⟩
    · have : a/Q ≤ N/Q := Nat.div_le_div_right (by omega)
      have := Nat.zero_le (N/Q)
      unfold B
      rcases hf a with h|h <;> omega
    · unfold w; split <;> apply hxs <;> omega
  obtain ⟨a,b,hab,hb,he⟩ := list_collision cs (fun a => f a :: w a (f a)) hmem
  obtain ⟨h1,h2⟩ := List.cons.inj he
  have hfa := hf a
  have hfb := hf b
  have hnq := Nat.zero_le (a/Q)
  have hnq' := Nat.zero_le (b/Q)
  have hns := Nat.zero_le (N/Q)
  by_cases hk : f a < s
  · have hu : U (a+f a) := by rcases hfa with h|h; exact h.2; omega
    simp only [w,←h1,if_pos hk] at h2
    have := hu (b+f a) (by omega) h2
    omega
  simp only [w,←h1,if_neg hk] at h2
  have hga : f a = s+a/Q ∧ ∀ l, l < s → ¬ U (a+l) := hfa.resolve_left (fun h => hk h.1)
  have hgb : f b = s+b/Q ∧ ∀ l, l < s → ¬ U (b+l) := hfb.resolve_left (fun h => by omega)
  have hq : a/Q = b/Q := by omega
  have hg : b ≤ a+2^d := by
    have h0 := Nat.div_add_mod a Q
    rw [hq] at h0
    have h3 := Nat.div_add_mod b Q
    have h4 := Nat.mod_lt b (show 0 < Q from Nat.two_pow_pos d)
    change b ≤ a+Q
    omega
  have hseg : Segment t x N L a b s := by
    refine ⟨hx,hp,hl,hm,hab,by omega,by omega,bits_prefix_eq (by omega) h2,?_⟩
    intro l hla hlb
    have := hga.2 (l-a) (by omega)
    rw [show a+(l-a) = l by omega] at this
    exact this
  obtain ⟨u,v,huv,hv,hw⟩ := list_collision ys (fun k => word t x (a+k) d)
    (fun k h => hys _ (by unfold s at hn'; omega))
  exact distinct_short hseg huv (by unfold s; omega) hd hg hw


theorem scaled_count {d : Nat} (hx : x ≤ t)
    (hp : ∀ a, a < N → 1 ≤ run t x a)
    (hl : 2*(N*(t+N+L)) < 2^L) (hm : (t+N+L+1)^2 < 2^L)
    (hd : d ≤ L) (xs ys : List (List Nat))
    (hxs : ∀ a, a < N → word t x a (L+1) ∈ xs)
    (hys : ∀ a, a < N → word t x a d ∈ ys)
    (hq : 2*xs.length ≤ 2^d) :
    N ≤ 2*((ys.length+L+2)*(xs.length+1)) := by
  have ht := two_scales hx hp hl hm hd xs ys hxs hys
  dsimp only at ht
  have hle := Nat.mul_le_mul_left (N/2^d) hq
  have hr := Nat.div_add_mod N (2^d)
  rw [Nat.mul_left_comm, Nat.mul_comm (N/2^d) (2^d)] at hle
  rw [Nat.add_mul,Nat.add_mul] at ht
  rw [Nat.mul_succ]
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega

end RumorH1.Slope
