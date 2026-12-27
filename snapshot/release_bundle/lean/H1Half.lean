import H1Spacing

/-! A nonterminating trajectory requires at least 2^(v/2) factors at each length v. -/
namespace RumorH1.Half
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity RumorH1.Entropy RumorH1.Spacing

variable {t x u v n m L s : Nat}

private theorem bands {xs : List (List Nat)} (hc : Cover t x v xs)
    (hl : xs.length ≤ 2^u) (hv : v = 2*u+1)
    (h : Data t x (2^(v*n)) L s) (hs : 2^(v*m) ≤ s)
    (hd : 2*(v*n) < s) (hm : v+2 ≤ m) (r : Nat) (hr : m ≤ r) (hr' : r ≤ n) :
    ∃ c, Fits (Near t x (2^(v*n)) L s (2^(v*r))) c ∧
      c + 2^(v*n+v-r) ≤ 2^(v*n-2) := by
  have hn : n ≤ v*n := by
    have := Nat.mul_le_mul_right n (show 1 ≤ v by omega); omega
  induction hr with
  | refl =>
    refine ⟨0,no_near h hs,?_⟩
    rw [Nat.zero_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | @step r hr ih =>
    obtain ⟨c,hc',hb⟩ := ih (by omega)
    change r+1 ≤ n at hr'
    have hrn := Nat.mul_le_mul_left v hr'
    have hrn' := Nat.mul_le_mul_left v (show r ≤ n by omega)
    obtain ⟨ys,hy,hy'⟩ := amplify hc hl (2*(r+1))
    have hN : 2^(v*n) ≤ (2^(v*n-v*r))*(2^(v*r)) := by
      rw [← Nat.pow_add,Nat.sub_add_cancel hrn']; exact Nat.le_refl _
    have he : v*(2*(r+1)) = v*(r+1) + v*(r+1) := by
      rw [Nat.two_mul,Nat.mul_add]
    have hstep := band (d := v*(2*(r+1))) h (Nat.two_pow_pos (v*r)) hN
      (by rw [he]; omega) (Q := 2^(v*(r+1))) (by rw [he,Nat.pow_add]; exact Nat.le_refl _) hy hy'
    have hh : (v*n-v*r)+u*(2*(r+1)) = v*n+v-(r+1) := by
      have hb' : v*r+v = u*(2*(r+1))+r+1 := by rw [hv]; grind
      omega
    rw [← Nat.pow_add,hh] at hstep
    refine ⟨c+2^(v*n+v-(r+1)),fits_split hc' hstep ?_,?_⟩
    · intro i hi
      by_cases hnext : Next t x (2^(v*n)) L i (2^(v*r))
      · exact Or.inl ⟨hi.1,hnext⟩
      · exact Or.inr ⟨hi,hnext⟩
    · change c+2^(v*n+v-(r+1))+2^(v*n+v-(r+1)) ≤ 2^(v*n-2)
      rw [show v*n+v-r = v*n+v-(r+1)+1 by omega,Nat.pow_succ] at hb
      omega




private theorem poly (b : Nat) (hb : 16 ≤ b) : 10*b*b+8 ≤ 2^b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : b = 15
    · subst b; decide
    have hl : 16 ≤ b := by omega
    have h := Nat.mul_le_mul_right b hl
    specialize ih hl
    rw [Nat.pow_succ]
    grind

private theorem sizes (hv : v = 2*u+1) (hm : t+v+20 ≤ m)
    (hn : n = v*m+6*u+10) (he : L = 2*(v*n)+5) :
    m ≤ n ∧ t ≤ 2^(v*n) ∧ 2^(v*m) ≤ 2^(v*n) ∧ L+1 < 2^(v*m) := by
  have h1 := Nat.mul_le_mul_right m (show 1 ≤ v by omega)
  rw [Nat.one_mul] at h1
  have h2 := Nat.mul_le_mul_right n (show 1 ≤ v by omega)
  rw [Nat.one_mul] at h2
  have h3 : v*m ≤ v*n := by omega
  have h4 : 10*(v*m)*(v*m)+8 ≤ 2^(v*m) := poly _ (by omega)
  have h5 := Nat.mul_le_mul (show v ≤ v*m by omega) (show n ≤ 5*(v*m) by omega)
  have h6 : 2*(v*n) ≤ 10*(v*m)*(v*m) := by grind
  have h7 := Nat.pow_le_pow_right (by decide : 0 < 2) h3
  have h8 : v*n < 2^(v*n) := Nat.lt_two_pow_self
  exact ⟨by omega,by omega,h7,by omega⟩

private theorem large (h1 : t ≤ 2^(v*n)) (h2 : L+1 ≤ 2^(v*n))
    (he : L = 2*(v*n)+5) :
    let N := 2^(v*n)
    2*(N*(t+N+L)) < 2^L ∧ (t+N+L+1)^2 < 2^L := by
  intro N
  have hsize : 2^L = (N*N)*32 := by
    rw [he,Nat.two_mul,Nat.pow_add,Nat.pow_add]
  have hnn := Nat.mul_pos (show 0 < N from Nat.two_pow_pos _) (show 0 < N from Nat.two_pow_pos _)
  have hh : t+N+L+1 ≤ N+N+N := by unfold N; omega
  have h3 := Nat.mul_le_mul_left N (show t+N+L ≤ N+N+N by omega)
  have h4 := Nat.mul_le_mul hh hh
  rw [Nat.mul_add N (N+N),Nat.mul_add N N N] at h3
  rw [Nat.add_mul (N+N) N,Nat.add_mul N N,Nat.mul_add N (N+N),Nat.mul_add N N N] at h4
  rw [Nat.pow_two]
  omega

private theorem budget {xs : List (List Nat)} (hc : Cover t x v xs)
    (hl : xs.length ≤ 2^u) (hv : v = 2*u+1)
    (hn : n = v*m+6*u+10)
    (he : L = 2*(v*n)+5) :
    Fits (fun i => i < 2^(v*n) ∧ ¬ Good t x (2^(v*n)) L (2^(v*m)) i)
      (2^(v*n-2)) := by
  have hle : L+1 ≤ v*(2*n+6) := by
    have : v*(2*n+6) = 2*(v*n)+6*v := by grind
    omega
  obtain ⟨ys,hy,hy'⟩ := amplify hc hl (2*n+6)
  have hc' : Cover t x (L+1) (ys.map (fun w => w.take (L+1))) := by
    intro a; exact List.mem_map.mpr ⟨_,hy a,bits_take _ _ hle⟩
  have ht := exceptional (N := 2^(v*n)) (s := 2^(v*m)) hc'
    (C := 2^(u*(2*n+6))) (by simpa using hy')
  apply fits_mono ht (fun _ p => p)
  rw [← Nat.pow_add]
  have hej : v*n = v*m+u*(2*n+6)+10 := by
    have h : v*n = 2*u*n+n := by rw [hv,Nat.add_mul,Nat.one_mul]
    rw [Nat.mul_add u,Nat.mul_comm u 6]
    rw [← Nat.mul_assoc u 2,Nat.mul_comm u 2]; omega
  have h0 : v*m ≤ v*m+u*(2*n+6) := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h0
  have hq := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show v*m+u*(2*n+6)+1 ≤ v*n-2 by omega)
  rw [Nat.pow_succ] at hq
  omega


theorem dies_half {xs : List (List Nat)} (hx : x ≤ t)
    (hc : Cover t x v xs) (hl : xs.length ≤ 2^u) (hv : v = 2*u+1) :
    Dies t x := by
  apply Classical.byContradiction
  intro hnz
  let m := t+v+20
  let k := v*m+6*u+10
  let l := 2*(v*k)+5
  let S := 2^(v*m)
  let N := 2^(v*k)
  have hmv : v+2 ≤ m := by unfold m; omega
  obtain ⟨hm,ht,hs,hl'⟩ := sizes (n := k) (L := l) hv (Nat.le_refl m) rfl rfl
  obtain ⟨h1,h2⟩ := large ht (Nat.le_trans (Nat.le_of_lt hl') hs) (show l = 2*(v*k)+5 by rfl)
  have h : Data t x N l S := by
    refine ⟨hx,?_,h1,h2,hl'⟩
    intro i _
    have hn : run t x i ≠ 0 := fun e => hnz ⟨i,e⟩
    omega
  have hd : 2*(v*k) < S := by change 2*(v*k)+5+1 < S at hl'; omega
  obtain ⟨c,hc',hb⟩ := bands hc hl hv h (Nat.le_refl S) hd hmv k hm (Nat.le_refl k)
  have he := budget (n := k) (L := l) hc hl hv rfl rfl
  have hall : Fits (fun i => i < N) (c+2^(v*k-2)) := by
    apply fits_split hc' he
    intro i hi
    by_cases hg : Good t x N l S i
    · have hpos : 0 < S := Nat.two_pow_pos _
      exact Or.inl ⟨hg,hg.2 i (Nat.le_refl i) (by omega)⟩
    · exact Or.inr ⟨hi,hg⟩
  have hkn : 2 ≤ v*k := by
    have h0 := Nat.mul_le_mul_right k (show 1 ≤ v by omega)
    rw [Nat.one_mul] at h0; omega
  have hn : N = 2^(v*k-2)*4 := by
    change 2^(v*k) = 2^(v*k-2)*2^2
    rw [← Nat.pow_add,Nat.sub_add_cancel hkn]
  have hpos := Nat.two_pow_pos (v*k-2)
  have hcc : c ≤ 2^(v*k-2) := Nat.le_trans (Nat.le_add_right _ _) hb
  have hlt : c+2^(v*k-2) < N := by omega
  obtain ⟨f,hf,hi⟩ := hall
  obtain ⟨i,j,hij,hj,heq⟩ := pigeonhole_nat (c+2^(v*k-2)) f (fun i h => hf i (by omega))
  exact hi i j (by omega) (by omega) hij heq


private theorem gain (a k : Nat) :
    a^(k+1)+(k+1)*a^k ≤ (a+1)^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.mul_le_mul_right (a+1) ih
    rw [← Nat.pow_succ (a+1)] at h
    have hh : a^(k+1+1)+(k+1+1)*a^(k+1) ≤
        (a^(k+1)+(k+1)*a^k)*(a+1) := by
      simp only [Nat.pow_succ]
      have h0 : 0 ≤ (k+1)*a^k := Nat.zero_le _
      grind
    exact Nat.le_trans hh h

private theorem shrink {a v : Nat} (ha0 : 0 < a) (h : a < 2^v) :
    ∃ k u : Nat, a^k ≤ 2^u ∧ 2*u+1 ≤ v*(2*k) := by
  let k := a+1
  have h1 := gain a a
  have h2 := Nat.pow_le_pow_left h k
  change (a+1)^k ≤ (2^v)^k at h2
  rw [← Nat.pow_mul] at h2
  have h3 : a^(a+1) ≤ (a+1)*a^a := by
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_right (a^a) (Nat.le_succ a)
  have h4 : a^k*2 ≤ 2^(v*k) := by
    change a^k+k*a^a ≤ (a+1)^k at h1
    change a^k ≤ k*a^a at h3
    omega
  by_cases hv : v = 0
  · subst v
    simp at h; omega
  have hvk := Nat.mul_pos (show 0 < v by omega) (show 0 < k by unfold k; omega)
  refine ⟨k,v*k-1,?_,?_⟩
  · have he : 2^(v*k) = 2^(v*k-1)*2 := by
      rw [← Nat.pow_succ,show (v*k-1).succ = v*k by omega]
    rw [he] at h4
    omega
  · rw [Nat.two_mul k, Nat.mul_add v k k]; omega

private theorem blocks {xs : List (List Nat)} (hc : Cover t x v xs) (k : Nat) :
    ∃ ys, Cover t x (v*k) ys ∧ ys.length = xs.length^k := by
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
    · have hlen : ∀ zs : List (List Nat),
          (zs.flatMap (fun w => xs.map (fun q => w ++ q))).length =
          zs.length * xs.length := by
        intro zs
        induction zs with
        | nil => simp
        | cons a zs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
      rw [hlen,hl,Nat.pow_succ]

theorem dies_of_square {xs : List (List Nat)} (hx : x ≤ t)
    (hc : Cover t x v xs) (h : xs.length^2 < 2^v) : Dies t x := by
  have hlen := List.idxOf_lt_length_of_mem (hc 0)
  obtain ⟨k,u,hu,hv⟩ := shrink (Nat.pow_pos (by omega : 0 < xs.length)) h
  obtain ⟨ys,hy,hl⟩ := blocks hc (2*k)
  have hcov : Cover t x (2*u+1) (ys.map (fun w => w.take (2*u+1))) := by
    intro a
    exact List.mem_map.mpr ⟨_,hy a,bits_take _ _ hv⟩
  apply dies_half hx hcov _ rfl
  rw [List.length_map,hl,Nat.pow_mul]
  exact hu

theorem square_bound {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) : 2^v ≤ xs.length^2 :=
  Nat.le_of_not_gt (fun h => hn (dies_of_square hx hc h))

theorem dies_iff_square (hx : x ≤ t) :
    Dies t x ↔ ∃ v xs, Cover t x v xs ∧ xs.length^2 < 2^v := by
  constructor
  · intro h
    obtain ⟨u,v,hu,hv,xs,hc,hs⟩ := (dies_iff_sparse hx).mp h
    have hlt : 2*u < v := by
      apply Nat.lt_of_not_ge; intro he
      have := Nat.mul_le_mul he (show v ≤ v+u by omega)
      omega
    refine ⟨v,xs,hc,?_⟩
    have h1 := Nat.pow_le_pow_left hs 2
    rw [← Nat.pow_mul, Nat.mul_comm u 2] at h1
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
    rw [Nat.pow_succ] at h2
    have := Nat.two_pow_pos (2*u)
    omega
  · rintro ⟨v,xs,hc,hs⟩
    exact dies_of_square hx hc hs

end RumorH1.Half
