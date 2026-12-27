import H1Slope

/-! Finite factor counts and a sharp threshold from the two-scale argument. -/
namespace RumorH1.Entropy
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.Complexity RumorH1.Slope

def Cover (t x v : Nat) (xs : List (List Nat)) : Prop :=
  ∀ a, word t x a v ∈ xs

private theorem prod_len (xs ys : List (List Nat)) :
    (xs.flatMap (fun w => ys.map (fun u => w ++ u))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem amplify {t x u v : Nat} {xs : List (List Nat)}
    (hc : Cover t x v xs) (hs : xs.length ≤ 2^u) (m : Nat) :
    ∃ ys, Cover t x (v*m) ys ∧ ys.length ≤ 2^(u*m) := by
  induction m with
  | zero =>
    refine ⟨[[]],?_,by simp⟩
    intro a; simp [word,bits]
  | succ m ih =>
    obtain ⟨ys,hy,hl⟩ := ih
    refine ⟨ys.flatMap (fun w => xs.map (fun q => w ++ q)),?_,?_⟩
    · intro a
      apply List.mem_flatMap.mpr
      refine ⟨_,hy a,List.mem_map.mpr ⟨_,hc (a+v*m),?_⟩⟩
      unfold word
      rw [Nat.mul_succ,bits_append _ _ (v*m) v,← run_add,Nat.add_assoc]
    · rw [prod_len,Nat.mul_succ,Nat.pow_add]
      exact Nat.mul_le_mul hl hs

private theorem poly {m : Nat} (hm : 6 ≤ m) : (m+1)*(m+1) ≤ 2^m := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 5
    · subst n; decide
    have hn' : 6 ≤ n := by omega
    specialize ih hn'
    rw [Nat.pow_succ]
    have h := Nat.mul_le_mul hn' hn'
    grind

private theorem setup {t u v m : Nat} (hu : 1 ≤ u) (hv : 2*u*(v+u) < v*v)
    (hm : t+v*v+6*u+20 ≤ m) :
    let L := v*(v*m)
    let d := v*(u*m+2)
    let A := u*(v*m+1)
    let D := u*(u*m+2)
    d ≤ L ∧ A+1 ≤ d ∧ t+L+1 ≤ 2^D ∧ 2*(A+D+4)+4 ≤ L := by
  intro L d A D
  have huv : u < v := by
    apply Nat.lt_of_not_ge
    intro h
    have h1 := Nat.mul_le_mul (show v ≤ 2*u by omega) (show v ≤ v+u by omega)
    omega
  have hvm := Nat.mul_le_mul_right m huv
  rw [Nat.succ_mul] at hvm
  have hdm : m ≤ D := by
    have h1 := Nat.mul_le_mul_right m hu
    have h2 := Nat.mul_le_mul_right (u*m+2) hu
    unfold D; omega
  refine ⟨Nat.mul_le_mul_left v (by omega),?_,?_,?_⟩
  · unfold A d
    rw [Nat.mul_add u,Nat.mul_one,Nat.mul_add v,
      ← Nat.mul_assoc u v,Nat.mul_comm u v,Nat.mul_assoc]
    omega
  · apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hdm)
    apply Nat.le_trans _ (poly (by omega))
    have h := Nat.mul_le_mul_right m (show v*v ≤ m by omega)
    unfold L
    rw [← Nat.mul_assoc,Nat.mul_succ (m+1), Nat.succ_mul]
    omega
  · have h := Nat.mul_le_mul_right m hv
    rw [Nat.succ_mul] at h
    unfold A D L
    grind

private theorem contradiction_scale {t x L d A D : Nat}
    (hx : x ≤ t) (hp : ∀ a, 1 ≤ run t x a)
    (hd : d ≤ L) (ha : A+1 ≤ d) (ht : t+L+1 ≤ 2^D)
    (hl : 2*(A+D+4)+4 ≤ L)
    (xs ys : List (List Nat)) (hxs : Cover t x (L+1) xs) (hys : Cover t x d ys)
    (hx' : xs.length ≤ 2^A) (hy' : ys.length ≤ 2^D) : False := by
  let N := 2^(A+D+4)
  have hdn : 2^D ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
  have hsize : 16*(N*N) ≤ 2^L := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hl
    rw [Nat.two_mul, Nat.pow_add, Nat.pow_add,show (2:Nat)^4=16 by decide] at h
    unfold N
    rw [Nat.mul_comm 16]
    exact h
  have hnn : 0 < N*N := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hm : (t+N+L+1)^2 < 2^L := by
    rw [Nat.pow_two]
    have hb := Nat.mul_le_mul (show t+N+L+1 ≤ N+N by omega) (show t+N+L+1 ≤ N+N by omega)
    rw [Nat.add_mul N N,Nat.mul_add N N N] at hb
    omega
  have hlarge : 2*(N*(t+N+L)) < 2^L := by
    have h := Nat.mul_le_mul_left N (show t+N+L ≤ N+N by omega)
    rw [Nat.mul_add N N N] at h
    omega
  have hq : 2*xs.length ≤ 2^d := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    rw [Nat.pow_succ] at h; omega
  have hc := scaled_count hx (fun a _ => hp a) hlarge hm hd xs ys
    (fun a _ => hxs a) (fun a _ => hys a) hq
  have h0 := Nat.two_pow_pos A
  have h1 := Nat.two_pow_pos D
  have hb := Nat.mul_le_mul (show ys.length+L+2 ≤ 2^D+2^D+2^D by omega)
    (show xs.length+1 ≤ 2^A+2^A by omega)
  rw [Nat.add_mul (2^D+2^D),Nat.add_mul (2^D),Nat.mul_add (2^D), Nat.mul_comm (2^D) (2^A)] at hb
  have := Nat.mul_pos h0 h1
  unfold N at hc
  rw [Nat.pow_add,Nat.pow_add,show (2:Nat)^4=16 by decide] at hc
  omega


/-- A low-complexity cover at just one length forces extinction. -/
theorem dies_of_cover {t x u v : Nat} {xs : List (List Nat)}
    (hx : x ≤ t) (hu : 1 ≤ u) (hv : 2*u*(v+u) < v*v)
    (hc : Cover t x v xs) (hs : xs.length ≤ 2^u) : Dies t x := by
  apply Classical.byContradiction
  intro hn
  have hp : ∀ a, 1 ≤ run t x a := by
    intro a
    have h : run t x a ≠ 0 := fun he => hn ⟨a,he⟩
    omega
  let m := t+v*v+6*u+20
  let L := v*(v*m)
  obtain ⟨hd,ha,ht,hl⟩ := setup (t := t) (m := m) hu hv (Nat.le_refl m)
  obtain ⟨ws,hw,hw'⟩ := amplify hc hs (v*m+1)
  obtain ⟨ys,hy,hy'⟩ := amplify hc hs (u*m+2)
  have hle : L+1 ≤ v*(v*m+1) := by
    have hv' : 0 < v := by by_cases he : v = 0; subst v; simp at hv; omega
    unfold L; rw [Nat.mul_succ v (v*m)]; omega
  have hws : Cover t x (L+1) (ws.map (fun w => w.take (L+1))) := by
    intro a
    exact List.mem_map.mpr ⟨_, hw a, bits_take _ _ hle⟩
  exact contradiction_scale hx hp hd ha ht hl _ _ hws hy (by simpa using hw') hy'

/-- No rounding of the logarithm of the dictionary size is required.
Taking powers lets this test approach the quadratic threshold arbitrarily closely. -/
theorem power_test {t x u v k : Nat} {xs : List (List Nat)}
    (hx : x ≤ t) (hu : 1 ≤ u) (hv : 2*u*(v*k+u) < (v*k)*(v*k))
    (hc : Cover t x v xs) (hs : xs.length^k ≤ 2^u) : Dies t x := by
  suffices h : ∃ ys, Cover t x (v*k) ys ∧ ys.length = xs.length^k by
    obtain ⟨ys,hy,hy'⟩ := h
    exact dies_of_cover hx hu hv hy (by omega)
  clear hs hv
  induction k with
  | zero =>
    refine ⟨[[]],?_,by simp⟩
    intro a; simp [word,bits]
  | succ k ih =>
    obtain ⟨ys,hy,hl⟩ := ih
    refine ⟨ys.flatMap (fun w => xs.map (fun q => w ++ q)),?_,?_⟩
    · intro a
      apply List.mem_flatMap.mpr
      refine ⟨_,hy a,List.mem_map.mpr ⟨_,hc (a+v*k),?_⟩⟩
      unfold word
      rw [Nat.mul_succ,bits_append _ _ (v*k) v,← run_add,Nat.add_assoc]
    · rw [prod_len,hl,Nat.pow_succ]

def Sparse (t x : Nat) : Prop :=
  ∃ u v : Nat, 1 ≤ u ∧ 2*u*(v+u) < v*v ∧
    ∃ xs : List (List Nat), Cover t x v xs ∧ xs.length ≤ 2^u

private theorem zeros (T L : Nat) : bits T 0 L = List.replicate L 0 := by
  induction L generalizing T with
  | zero => rfl
  | succ L ih => simp [bits,bit,ih,List.replicate_succ]

theorem dies_iff_sparse {t x : Nat} (hx : x ≤ t) : Dies t x ↔ Sparse t x := by
  constructor
  · rintro ⟨k,hk⟩
    let u := k+1
    let v := 3*u
    have h0 : 1 ≤ u := by unfold u; omega
    have hv : 2*u*(v+u) < v*v := by
      have : 0 < u*u := Nat.mul_pos h0 h0
      unfold v; grind
    refine ⟨u,v,h0,hv,(List.range u).map (fun a => word t x a v),?_,?_⟩
    · intro a
      apply List.mem_map.mpr
      by_cases ha : a < k
      · exact ⟨a,List.mem_range.mpr (by unfold u; omega),rfl⟩
      · refine ⟨k,List.mem_range.mpr (by unfold u; omega),?_⟩
        unfold word
        rw [hk,zero_at_of_dies_of_le hk (by omega : k ≤ a),zeros,zeros]
    · rw [List.length_map,List.length_range]
      exact Nat.le_of_lt (Nat.lt_two_pow_self)
  · rintro ⟨u,v,hu,hv,xs,hc,hs⟩
    exact dies_of_cover hx hu hv hc hs

theorem H1_iff_sparse :
    RumorH1.ExitSieve.AllDie ↔ ∀ t x : Nat, 1 ≤ x → x ≤ t → Sparse t x := by
  constructor
  · exact fun h t x hp hx => (dies_iff_sparse hx).mp (h t x hp hx)
  · exact fun h t x hp hx => (dies_iff_sparse hx).mpr (h t x hp hx)

end RumorH1.Entropy

