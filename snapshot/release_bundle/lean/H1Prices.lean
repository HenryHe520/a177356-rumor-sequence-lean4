import H1Bands
namespace RumorH1.Prices
open RumorH1 RumorH1.SecondDiff RumorH1.Complexity RumorH1.Spacing RumorH1.Bands

def Peak (U : Nat → Int) (N i : Nat) : Prop :=
  i < N ∧ ∀ j, i < j → j ≤ N → U j < U i

private theorem last (U : Nat → Int) (A : Int) (h0 : A ≤ U 0) (N : Nat) :
    ∃ i, i ≤ N ∧ A ≤ U i ∧ ∀ j, i < j → j ≤ N → U j < A := by
  induction N with
  | zero => exact ⟨0,Nat.le_refl _,h0,fun j hj hj' => by omega⟩
  | succ n ih =>
    by_cases h : A ≤ U (n+1)
    · exact ⟨n+1,Nat.le_refl _,h,fun j hj hj' => by omega⟩
    obtain ⟨i,hi,ha,hb⟩ := ih
    refine ⟨i,by omega,ha,?_⟩
    intro j hj hj'
    by_cases he : j = n+1
    · rw [he]; omega
    exact hb j hj (by omega)

theorem peak_bound {U : Nat → Int} {N C : Nat} {B : Int}
    (hb : 0 < B) (hs : ∀ i, i < N → U i-B ≤ U (i+1))
    (hf : Fits (Peak U N) C) : U 0-U N ≤ C*B := by
  apply Int.le_of_not_gt
  intro hn
  let A := fun k : Nat => U 0-(k : Int)*B
  have hA : ∀ k, A k ≤ U 0 := by
    intro k
    have := Int.mul_nonneg (by omega : 0 ≤ (k : Int)) (by omega : 0 ≤ B)
    unfold A; omega
  let f := fun k => Classical.choose (last U (A k) (hA k) N)
  have hspec : ∀ k, f k ≤ N ∧ A k ≤ U (f k) ∧ ∀ j, f k < j → j ≤ N → U j < A k :=
    fun k => Classical.choose_spec (last U (A k) (hA k) N)
  have hpeak : ∀ k ≤ C, Peak U N (f k) := by
    intro k hk
    obtain ⟨hi,ha,hj⟩ := hspec k
    have hle := Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hk : (k : Int) ≤ C)
      (by omega : 0 ≤ B)
    unfold A at ha hj
    refine ⟨?_,fun j h h' => Int.lt_of_lt_of_le (hj j h h') ha⟩
    by_cases he : f k = N
    · rw [he] at ha; omega
    omega
  obtain ⟨g,hg,hinj⟩ := hf
  obtain ⟨a,b,hab,hb',he⟩ := pigeonhole_nat C (fun k => g (f k))
    (fun k hk => hg _ (hpeak k hk))
  have h1 := hpeak a (by omega)
  have h2 := hpeak b hb'
  have h3 := hs (f a) h1.1
  have h4 := (hspec a).2.1
  have h5 : A b ≤ A a-B := by
    have h6 := Int.mul_le_mul_of_nonneg_right (show (a : Int)+1 ≤ b by omega) (by omega : 0 ≤ B)
    rw [Int.add_mul,Int.one_mul] at h6
    unfold A; omega
  have hlt : f a < f b := by
    apply Nat.lt_of_not_ge
    intro h
    have h6 := (hspec b).2.2 (f a+1) (by omega) (by have := h1.1; omega)
    omega
  exact hinj _ _ h1 h2 hlt he

/-- Finite information inequality. U is a cumulative cost minus a linear
target. Only prefixes on which the cost falls below target need encoding. -/
theorem finite_bound {t x N l H J D : Nat} {B : Int} {U : Nat → Int}
    (h : Scale t x N l H J D) (hD : 4 ≤ D)
    (hb : 0 < B) (hs : ∀ i, i < N → U i-B ≤ U (i+1))
    (dict : Nat → List (List Nat))
    (hc : ∀ d, 1 ≤ d → d ≤ l → ∀ i, i+d ≤ N → U (i+d) < U i → word t x i d ∈ dict d)
    (r : Nat) (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r) :
    U 0-U N ≤ ((budget N D dict r + (dict l).length + l : Nat) : Int)*B := by
  let G := fun i => Peak U N i ∧ i+l ≤ N
  let ys := fun d => if d = 0 then [[]] else dict d
  have hcov : ∀ d ≤ l, ∀ i, G i → word t x i d ∈ ys d := by
    intro d hd i gi
    obtain ⟨hp,hi⟩ := gi
    by_cases he : d = 0
    · subst d; simp [word,ys,RumorH1.Bits.bits]
    · simp only [ys,if_neg he]
      exact hc d (by omega) hd i (by omega) (hp.2 _ (by omega) (by omega))
  have hsel := selected h hD ys hcov (fun _ hi => hi.1.1) r hr hn
  have he : ∀ a, budget N D ys a = budget N D dict a := by
    intro a
    induction a with
    | zero => rfl
    | succ a ih => simp [budget,ih,ys] at *
  rw [he,show ys l = dict l by unfold ys; rw [if_neg (by omega)]] at hsel
  have hend : Fits (fun i => i < N ∧ N < i+l) l := by
    refine ⟨fun i => N-i,?_,?_⟩
    · intro i hi; dsimp only; omega
    · intro i j hi hj hij; dsimp only; omega
  apply peak_bound hb hs
  apply fits_split hsel hend
  intro i hp
  by_cases hi : i+l ≤ N
  · exact Or.inl ⟨hp,hi⟩
  · exact Or.inr ⟨hp.1,by omega⟩



/-- Each exceptional interval forces many starts in one common set of marks.
Costs may be chosen independently on each interval. -/
theorem local_bound {t x a m l C : Nat} {U : Nat → Int} {B : Int}
    (hb : 0 < B) (hs : ∀ i, i < m → U i-B ≤ U (i+1))
    (dict : Nat → List (List Nat))
    (hc : ∀ d, 1 ≤ d → d ≤ l → ∀ i, i+d ≤ m → U (i+d) < U i →
      word t x (a+i) d ∈ dict d)
    (hf : Fits (fun i => i+l ≤ m ∧ ∀ d, 1 ≤ d → d ≤ l → word t x (a+i) d ∈ dict d) C) :
    U 0-U m ≤ ((C+l : Nat) : Int)*B := by
  have hend : Fits (fun i => i < m ∧ m < i+l) l := by
    refine ⟨fun i => m-i,?_,?_⟩
    · intro i hi; dsimp only; omega
    · intro i j hi hj hij; dsimp only; omega
  apply peak_bound hb hs
  apply fits_split hf hend
  intro i hp
  by_cases hi : i+l ≤ m
  · exact Or.inl ⟨hi,fun d hd hd' => hc d hd hd' i (by omega) (hp.2 _ (by omega) (by omega))⟩
  · exact Or.inr ⟨hp.1,by omega⟩

theorem mark_bound {t x N l H J D r : Nat}
    (h : Scale t x N l H J D) (hD : 4 ≤ D)
    (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r)
    (dict : Nat → List (List Nat)) (hzero : [] ∈ dict 0) :
    Fits (fun i => i < N ∧ ∀ d, 1 ≤ d → d ≤ l → word t x i d ∈ dict d)
      (budget N D dict r + (dict l).length) := by
  apply selected h hD dict _ (fun _ hi => hi.1) r hr hn
  intro d hd i gi
  by_cases he : d = 0
  · subst d; exact hzero
  exact gi.2 d (by omega) hd

end RumorH1.Prices
