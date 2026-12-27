import H1Missing

/-! Quantitative lower bound on missing dyadic valuations for the weights
2^j * (S-j) of a reversed binary word. -/
namespace RumorH1.WeightLoss
open RumorH1.Missing

def weight (S j : Nat) := 2^j * (S-j)
def weights (S k : Nat) := (List.range k).map (weight S)
def Val (w i : Nat) : Prop := w % 2^(i+1) = 2^i

private theorem val_not_dvd {w i : Nat} (h : Val w i) :
    ¬ 2^(i+1) ∣ w := by
  intro hd
  unfold Val at h
  rw [Nat.mod_eq_zero_of_dvd hd] at h
  have := Nat.two_pow_pos i
  omega

private theorem val_dvd {w i : Nat} (h : Val w i) : 2^i ∣ w := by
  unfold Val at h
  rw [Nat.dvd_iff_mod_eq_zero,← Nat.mod_mod_of_dvd w
    (Nat.pow_dvd_pow 2 (show i ≤ i+1 by omega)),h,Nat.mod_self]

theorem val_unique {w i j : Nat} (hi : Val w i) (hj : Val w j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact False.elim (val_not_dvd hi (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (val_dvd hj)))
  · exact h
  · exact False.elim (val_not_dvd hj (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (val_dvd hi)))

theorem weight_val {S j l : Nat} (h : Val (S-j) l) :
    Val (weight S j) (j+l) := by
  unfold Val weight
  rw [Nat.add_assoc,Nat.pow_add,Nat.mul_mod_mul_left,h,Nat.pow_add]

def skip (n : Nat) : Bool :=
  decide (n%4 = 2 ∨ n%16 = 8 ∨ n%64 = 32 ∨ n%128 = 64)

private theorem relocate {S k i j : Nat} (hs : k ≤ S) (hi : i < k)
    (hj : j < k) (hv : Val (weight S j) i) :
    ∃ u, u < k ∧ skip (S-u) = false ∧ Val (weight S u) i := by
  by_cases h : skip (S-j) = true
  · simp only [skip,decide_eq_true_eq] at h
    have shift : ∀ l, Val (S-j) l → i = j+l :=
      fun l hl => val_unique hv (weight_val hl)
    rcases h with h|h|h|h
    · have he := shift 1 h
      refine ⟨i,hi,by simp only [skip,decide_eq_false_iff_not]; omega,?_⟩
      exact weight_val (j := i) (l := 0) (show (S-i)%2 = 1 by omega)
    · have he := shift 3 h
      refine ⟨i,hi,by simp only [skip,decide_eq_false_iff_not]; omega,?_⟩
      exact weight_val (j := i) (l := 0) (show (S-i)%2 = 1 by omega)
    · have he := shift 5 h
      refine ⟨i,hi,by simp only [skip,decide_eq_false_iff_not]; omega,?_⟩
      exact weight_val (j := i) (l := 0) (show (S-i)%2 = 1 by omega)
    · have he := shift 6 h
      refine ⟨j+4,by omega,by simp only [skip,decide_eq_false_iff_not]; omega,?_⟩
      rw [show i = (j+4)+2 by omega]
      exact weight_val (l := 2) (show (S-(j+4))%8 = 4 by omega)
  · exact ⟨j,hj,by simp [h],hv⟩

open Classical in
noncomputable def tag (w : Nat) :=
  if h : ∃ i, Val w i then Classical.choose h else 0

theorem tag_val {w i : Nat} (h : Val w i) : tag w = i := by
  unfold tag
  split
  · rename_i he
    exact val_unique (Classical.choose_spec he) h
  · rename_i he
    exact False.elim (he ⟨i,h⟩)

open Classical in
private theorem present_len (ws : List Nat) (k : Nat) :
    ((List.range k).filter (fun i => decide (¬ MissingAt ws i))).length +
      missing ws k = k := by
  induction k with
  | zero => simp [missing]
  | succ k ih =>
    rw [List.range_succ,List.filter_append,List.length_append,missing]
    by_cases h : MissingAt ws k <;> simp [h] at ih ⊢ <;> omega

theorem skip_le_missing {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => skip (S-j)) ≤ missing (weights S k) k := by
  classical
  let p := fun i => decide (¬ MissingAt (weights S k) i)
  let f := fun j => skip (S-j)
  let g := fun j => !(f j)
  have sub : (List.range k).filter p ⊆
      ((List.range k).filter g).map (fun j => tag (weight S j)) := by
    intro i hi
    obtain ⟨hik,hp⟩ := List.mem_filter.mp hi
    have hlt := List.mem_range.mp hik
    have hn : ¬ MissingAt (weights S k) i := of_decide_eq_true hp
    have he : ∃ j, j < k ∧ Val (weight S j) i := by
      apply Classical.byContradiction
      intro h
      apply hn
      intro w hw hw'
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hw
      exact h ⟨j,List.mem_range.mp hj,hw'⟩
    obtain ⟨j,hj,hv⟩ := he
    obtain ⟨u,hu,hg,hval⟩ := relocate hs hlt hj hv
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨List.mem_range.mpr hu,
      by simp [g,f,hg]⟩,tag_val hval⟩
  have nd : ((List.range k).filter p).Nodup := List.Pairwise.filter p List.nodup_range
  have hle := nd.length_le_of_subset sub
  rw [List.length_map] at hle
  have hcount : ∀ l : List Nat, l.countP f + (l.filter g).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.countP_cons,List.length_cons,List.filter_cons]
      cases he : f x <;> simp [g,he] at * <;> omega
  have hc := hcount (List.range k)
  rw [List.length_range] at hc
  have hh := present_len (weights S k) k
  change ((List.range k).filter p).length + _ = _ at hh
  change (List.range k).countP f ≤ _
  omega


private theorem count4 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%4 = 2)) +
    (S-k+2)/4 = (S+2)/4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [List.range_succ,List.countP_append,List.countP_cons,List.countP_nil]
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem count16 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%16 = 8)) +
    (S-k+8)/16 = (S+8)/16 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [List.range_succ,List.countP_append,List.countP_cons,List.countP_nil]
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem count64 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%64 = 32)) +
    (S-k+32)/64 = (S+32)/64 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [List.range_succ,List.countP_append,List.countP_cons,List.countP_nil]
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem count128 {S k : Nat} (hs : k ≤ S) :
    (List.range k).countP (fun j => decide ((S-j)%128 = 64)) +
    (S-k+64)/128 = (S+64)/128 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    rw [List.range_succ,List.countP_append,List.countP_cons,List.countP_nil]
    simp only [decide_eq_true_eq]
    split <;> omega

private theorem count_add (S : Nat) (l : List Nat) :
    l.countP (fun j => skip (S-j)) =
      l.countP (fun j => decide ((S-j)%4 = 2)) +
      l.countP (fun j => decide ((S-j)%16 = 8)) +
      l.countP (fun j => decide ((S-j)%64 = 32)) +
      l.countP (fun j => decide ((S-j)%128 = 64)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.countP_cons, skip, decide_eq_true_eq] at ih ⊢
    split <;> split <;> split <;> split <;> split <;> omega

theorem loss {S k : Nat} (hs : k ≤ S) :
    43*k ≤ 128*missing (weights S k) k + 512 := by
  have h := skip_le_missing hs
  rw [count_add] at h
  have h4 : k ≤ 4 * (List.range k).countP (fun j => decide ((S-j)%4 = 2)) + 4 := by
    have hr := count4 hs
    omega
  have h16 : k ≤ 16 * (List.range k).countP (fun j => decide ((S-j)%16 = 8)) + 16 := by
    have hr := count16 hs
    omega
  have h64 : k ≤ 64 * (List.range k).countP (fun j => decide ((S-j)%64 = 32)) + 64 := by
    have hr := count64 hs
    omega
  have h128 : k ≤ 128 * (List.range k).countP (fun j => decide ((S-j)%128 = 64)) + 128 := by
    have hr := count128 hs
    omega
  omega

theorem flat_requires {S k d : Nat} {X : List Nat} (hs : k ≤ S)
    (hd : 128*d+512 ≤ 43*k) (hf : Flat (sums X (weights S k)) k) :
    2^d ∣ X.length := by
  have hh := loss hs
  exact Nat.dvd_trans (Nat.pow_dvd_pow 2 (show d ≤ missing (weights S k) k by omega))
    (flat_dvd hf)

theorem nonflat {S k v : Nat} {X : List Nat} (hs : k ≤ S)
    (hk : 128*v+640 ≤ 43*k) (hv : ¬ 2^(v+1) ∣ X.length) :
    ¬ Flat (sums X (weights S k)) k := by
  intro hf
  exact hv (flat_requires hs (by omega : 128*(v+1)+512 ≤ 43*k) hf)

end RumorH1.WeightLoss
