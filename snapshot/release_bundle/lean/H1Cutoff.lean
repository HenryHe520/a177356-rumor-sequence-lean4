import H1Distinct

/-! A short internal repeat excludes every small denominator of a longer repeat. -/
namespace RumorH1.Cutoff
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity RumorH1.Four RumorH1.Grid RumorH1.Bands
  RumorH1.Spacing RumorH1.Rounding RumorH1.Distinct

variable {t x N l H J D i a b d r : Nat} {p q : Int}

def Internal (t x i D d : Nat) : Prop :=
  ∃ a b, a < b ∧ b ≤ D ∧ word t x (i+a) d = word t x (i+b) d

theorem match_cut (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hd : d ≤ J) (hrep : Internal t x i D d) : R d ≤ q := by
  obtain ⟨a,b,hab,hb,hw⟩ := hrep
  exact Int.le_of_not_gt (fun hn => distinct_short h m hab hb (by omega) hn hw)

theorem small_dictionary (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hd : d ≤ J) {xs : List (List Nat)} (hs : xs.length ≤ D)
    (hc : ∀ a ≤ D, word t x (i+a) d ∈ xs) : R d ≤ q := by
  obtain ⟨a,b,hab,hb,hw⟩ := list_collision xs (fun k => word t x (i+k) d)
    (fun k hk => hc k (by omega))
  exact match_cut h m hd ⟨a,b,hab,by omega,hw⟩

theorem gap_of_repeat (h : Scale t x N l H J D) {j : Nat}
    (hij : i < j) (hj : j < N) (hw : word t x i l = word t x j l)
    (hd : d ≤ J) (hrep : Internal t x i D d) : i+2^d ≤ j := by
  obtain ⟨p,q,hq,hqa,hs⟩ := reduce (u := dz t x i j) (show 0 < dt i j by unfold dt; omega)
  have m : Match t x N l i p q := ⟨hq,j,hij,hj,hqa,hs,hw⟩
  have := match_cut h m hd hrep
  unfold R at this; unfold dt at hqa; omega

theorem gap_of_unit (h : Scale t x N l H J D) {j : Nat}
    (hij : i < j) (hj : j < N) (hw : word t x i l = word t x j l)
    (ha : a+1 < D) (hz : run t x (i+a) = 1) :
    i+(t+i+a)+1 < j := by
  obtain ⟨p,q,hq,hqa,hs⟩ := reduce (u := dz t x i j) (show 0 < dt i j by unfold dt; omega)
  have m : Match t x N l i p q := ⟨hq,j,hij,hj,hqa,hs,hw⟩
  have := unit_gap h m ha hz
  unfold dt at hqa; omega

def cost (N d : Nat) (dict : Nat → List (List Nat)) : Nat → Nat
  | 0 => 0
  | r+1 => if r+1 < d then 0 else
      cost N d dict r + 2*((N/2^r+1)*(dict (2*(r+1)+1)).length)

private theorem above {G : Nat → Prop} (h : Scale t x N l H J D) (hd : 1 ≤ d)
    (hcut : ∀ i, G i → ∀ p q, Match t x N l i p q → R d ≤ q)
    (dict : Nat → List (List Nat)) (hc : ∀ k ≤ l, ∀ i, G i → word t x i k ∈ dict k)
    (hr : 2*r+1 ≤ l) :
    Fits (fun i => G i ∧ ∃ p q, Match t x N l i p q ∧ q ≤ R r) (cost N d dict r) := by
  have empty : ∀ s, s < d → Fits (fun i => G i ∧ ∃ p q,
      Match t x N l i p q ∧ q ≤ R s) 0 := by
    intro s hs
    have hl : R s < R d := by
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hs
      rw [Nat.pow_succ] at hh
      have := Nat.two_pow_pos s
      unfold R; omega
    have hem : ∀ i, (G i ∧ ∃ p q, Match t x N l i p q ∧ q ≤ R s) → False := by
      rintro i ⟨gi,p,q,m,hq⟩
      have := hcut i gi p q m; omega
    exact ⟨fun _ => 0,fun i g => (hem i g).elim,fun i _ g => (hem i g).elim⟩
  induction r with
  | zero => exact empty 0 hd
  | succ r ih =>
    rw [cost]
    split
    · rename_i hs; exact empty _ hs
    · have hp := Nat.two_pow_pos r
      have hn : N ≤ (N/2^r+1)*2^r := by
        have := Nat.div_add_mod N (2^r)
        have := Nat.mod_lt N hp
        rw [Nat.succ_mul,Nat.mul_comm (N/2^r)]; omega
      have hq : 2*(((2^(r+1) : Nat) : Int)*(2^(r+1) : Nat)) ≤ R (2*(r+1)+1) := by
        unfold R
        rw [Nat.pow_succ _ (2*(r+1)),Nat.two_mul (r+1),Nat.pow_add _ (r+1) (r+1)]
        simp only [Int.natCast_mul]; grind
      have ht := one_class h hp hn hr hq (hc _ hr) True
      have hf := one_class h hp hn hr hq (hc _ hr) False
      rw [Nat.two_mul ((N/2^r+1)*_)]
      have hz := fits_split ht hf (T := fun i => G i ∧ ∃ p q,
        Match t x N l i p q ∧ R r ≤ q ∧ q ≤ R (r+1)) (by
          rintro i ⟨gi,p,q,m,hl,hu⟩
          by_cases htag : E t x i p q J = 0
          · exact Or.inl ⟨gi,p,q,m,hl,hu,by simp [htag]⟩
          · exact Or.inr ⟨gi,p,q,m,hl,hu,by simp [htag]⟩)
      apply fits_split (ih (by omega)) hz
      rintro i ⟨gi,p,q,m,hu⟩
      by_cases hle : q ≤ R r
      · exact Or.inl ⟨gi,p,q,m,hle⟩
      · exact Or.inr ⟨gi,p,q,m,by omega,hu⟩

theorem selected_cut {G : Nat → Prop} (h : Scale t x N l H J D)
    (hd : 1 ≤ d) (hcut : ∀ i, G i → ∀ p q, Match t x N l i p q → R d ≤ q)
    (dict : Nat → List (List Nat))
    (hc : ∀ k ≤ l, ∀ i, G i → word t x i k ∈ dict k)
    (hg : ∀ i, G i → i < N)
    (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r) :
    Fits G (cost N d dict r + (dict l).length) := by
  let Last := fun i => G i ∧ ∀ a, i < a → a < N → word t x i l ≠ word t x a l
  have hlast : Fits Last (dict l).length := by
    rw [← Nat.one_mul (dict l).length]
    apply fits_tag (fun _ => 0) (fun i => word t x i l) (dict l) (Nat.le_refl _)
      (fun _ _ => by decide) (fun i g => hc l (Nat.le_refl _) i g.1)
    exact fun i a g g' hia _ hw => g.2 a hia (hg a g'.1) hw
  apply fits_split (above h hd hcut dict hc hr) hlast
  intro i gi
  by_cases h0 : ∃ a, i < a ∧ a < N ∧ word t x i l = word t x a l
  · obtain ⟨a,hia,ha,he⟩ := h0
    obtain ⟨p,q,hq,hqa,hs⟩ := reduce (u := dz t x i a) (show 0 < dt i a by unfold dt; omega)
    exact Or.inl ⟨gi,p,q,⟨hq,a,hia,ha,hqa,hs,he⟩,by unfold dt at hqa; unfold R; omega⟩
  · exact Or.inr ⟨gi,fun a hia ha hw => h0 ⟨a,hia,ha,hw⟩⟩

end RumorH1.Cutoff
