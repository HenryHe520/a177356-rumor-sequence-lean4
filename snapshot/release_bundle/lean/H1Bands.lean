import H1Grid
namespace RumorH1.Bands
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity RumorH1.Four RumorH1.Grid RumorH1.Spacing

variable {t x i j a b d k l H J : Nat} {p q u v : Int}

private theorem prefix_est (hx : x ≤ t) (hq : 0 < q)
    (hb : -(H : Int) ≤ E t x i p q (d+k) ∧ E t x i p q (d+k) ≤ H) :
    -(H : Int) ≤ R k*E t x i p q d ∧ R k*E t x i p q d ≤ H+q*R k := by
  have hc := Cw_lt_pow (word t x (i+d) k) (bits_mem (run_le_layer hx _) _)
  rw [show (word t x (i+d) k).length = k from bits_length _ _ _] at hc
  have h1 := Int.mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ (Cw (word t x (i+d) k) : Int))
  have h2 := Int.mul_le_mul_of_nonneg_left
    (show (Cw (word t x (i+d) k) : Int) ≤ R k by unfold R; omega) (by omega : 0 ≤ q)
  rw [advance] at hb
  unfold E at hb ⊢; omega

private theorem weighted {A : Int} (he : -(H : Int) ≤ A ∧ A ≤ H+q*R k)
    (hv : 0 < v ∧ v ≤ H) :
    -((H : Int)*H) ≤ v*A ∧ v*A ≤ (H : Int)*H+v*(q*R k) := by
  have h1 := Int.mul_le_mul_of_nonneg_left he.1 (by omega : 0 ≤ v)
  have h2 := Int.mul_le_mul_of_nonneg_left he.2 (by omega : 0 ≤ v)
  have h3 := Int.mul_le_mul_of_nonneg_right hv.2 (by omega : 0 ≤ (H : Int))
  rw [Int.mul_neg] at h1
  rw [Int.mul_add] at h2
  omega

theorem cross (hx : x ≤ t) (hq : 0 < q ∧ q ≤ H) (hv : 0 < v ∧ v ≤ H)
    (hb : -(H : Int) ≤ E t x i p q (d+k) ∧ E t x i p q (d+k) ≤ H)
    (hc : -(H : Int) ≤ E t x a u v (d+k) ∧ E t x a u v (d+k) ≤ H)
    (hd : 2*(q*v) ≤ R d) (hl : 4*((H : Int)*H) < R (d+k))
    (he : word t x i d = word t x a d) : v*p = q*u := by
  have h1 := weighted (prefix_est hx hq.1 hb) hv
  have h2 := weighted (prefix_est hx hv.1 hc) hq
  have hr : R (d+k) = R d*R k := by unfold R; rw [Nat.pow_add,Int.natCast_mul]
  have hp : 0 < R k := by unfold R; exact_mod_cast Nat.two_pow_pos k
  have h3 := Int.mul_le_mul_of_nonneg_right hd (by omega : 0 ≤ R k)
  rw [Int.mul_assoc 2,Int.mul_assoc q,← hr] at h3
  rw [Int.mul_left_comm v q (R k)] at h1
  have hz := small_multiple (show 0 < R (d+k) by unfold R; exact_mod_cast Nat.two_pow_pos _)
    (z := v*p-q*u) (w := v*(R k*E t x i p q d) - q*(R k*E t x a u v d))
    (by unfold E; rw [he,hr]; grind) (by omega)
  omega

def Reduced (p q : Int) : Prop :=
  0 < q ∧ ∀ a b : Int, 0 < b → b*p = q*a → q ≤ b

theorem reduce {u v : Int} (hv : 0 < v) :
    ∃ p q : Int, Reduced p q ∧ q ≤ v ∧ q*u = v*p := by
  suffices h : ∀ n : Nat, (∃ b : Nat, 0 < b ∧ b ≤ n ∧ ∃ a : Int, (b : Int)*u = v*a) →
        ∃ p q : Int, Reduced p q ∧ q ≤ n ∧ q*u = v*p by
    have hh := h v.toNat ⟨v.toNat,by omega,by omega,u,by rw [Int.toNat_of_nonneg (by omega : 0 ≤ v)]⟩
    simpa [Int.toNat_of_nonneg (by omega : 0 ≤ v)] using hh
  intro n
  induction n with
  | zero => rintro ⟨b,hb,hb',_⟩; omega
  | succ n ih =>
    rintro ⟨b,hb,hb',a,he⟩
    by_cases h : ∃ c : Nat, 0 < c ∧ c ≤ n ∧ ∃ d : Int, (c : Int)*u = v*d
    · obtain ⟨p,q,hq,hq',hs⟩ := ih h
      exact ⟨p,q,hq,by omega,hs⟩
    refine ⟨a,b,⟨by omega,?_⟩,by omega,he⟩
    intro r s hs hr
    apply Int.le_of_not_gt
    intro hlt
    apply h
    refine ⟨s.toNat,by omega,by omega,r,?_⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ s)]
    apply Int.eq_of_mul_eq_mul_left (by omega : (b : Int) ≠ 0)
    have h1 := congrArg (fun z : Int => s*z) he
    have h2 := congrArg (fun z : Int => v*z) hr
    grind


structure Match (t x N l i : Nat) (p q : Int) : Prop where
  reduced : Reduced p q
  pair : ∃ j, i < j ∧ j < N ∧ q ≤ dt i j ∧ q*dz t x i j = dt i j*p ∧
    word t x i l = word t x j l

structure Scale (t x N l H J D : Nat) : Prop where
  valid : x ≤ t
  live : ∀ i, i < N+D → 1 ≤ run t x i
  size : t+N+l ≤ H
  room : D+(J+J) ≤ l
  lower : 5*(H : Int) < R J
  power : 4*((H : Int)*H) < R l

variable {N D : Nat}

theorem match_bounds (h : Scale t x N l H J D) (m : Match t x N l i p q) :
    i < N ∧ 0 < q ∧ q ≤ N ∧ (D : Int) < 2*(q+1) ∧
      ∀ k ≤ l, -(H : Int) ≤ E t x i p q k ∧ E t x i p q k ≤ H := by
  obtain ⟨j,hj,hj',hg,hs,hw⟩ := m.pair
  have ht := h.size
  have hp := m.reduced.1
  have hq : q ≤ N := by unfold dt at hg; omega
  refine ⟨by omega,hp,hq,?_,fun k hk =>
    match_bound h.valid ⟨hp,hg⟩ hs hw (by omega) hk⟩
  have he : (q.toNat : Int) = q := by omega
  have hden := denominator_bound (Q := q.toNat) h.valid
    (fun a _ ha => h.live a (by omega)) (by rw [he]; exact ⟨hp,hg⟩)
    (p := p) (by rw [he]; exact hs) hw (by omega) h.lower h.room
  omega

theorem spacing (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (n : Match t x N l a u v) (hia : i < a)
    (hd : d ≤ l) (hq : 2*(q*v) ≤ R d)
    (tag : E t x i p q J = 0 ↔ E t x a u v J = 0)
    (hw : word t x i d = word t x a d) :
    q ≤ dt i a := by
  obtain ⟨hi,hp,hp',_,hb⟩ := match_bounds h m
  obtain ⟨ha,hu,hu',_,hc⟩ := match_bounds h n
  have ht := h.size
  have hl := h.room
  have he := cross (k := l-d) h.valid ⟨hp,by omega⟩ ⟨hu,by omega⟩ (hb _ (by omega))
    (hc _ (by omega)) hq (by rw [Nat.add_sub_of_le hd]; exact h.power) hw
  have hqv := m.reduced.2 u v hu he
  have hvq := n.reduced.2 p q hp he.symm
  have heq : v = q := by omega
  subst v
  have heq' : p = u := Int.eq_of_mul_eq_mul_left (by omega : q ≠ 0) he
  subst u
  have hi' := same_I h.valid ⟨hp,by omega⟩ (by omega : t+i+(J+J) ≤ H)
    (by omega : t+a+(J+J) ≤ H) h.lower (hb _ (by omega)) (hc _ (by omega)) tag
  apply m.reduced.2 (dz t x i a) (dt i a) (by unfold dt; omega)
  unfold I at hi'
  unfold dz dt
  grind

def Class (t x N l J P Q : Nat) (z : Prop) (i : Nat) : Prop :=
  ∃ p q, Match t x N l i p q ∧ (P : Int) ≤ q ∧ q ≤ Q ∧ (E t x i p q J = 0 ↔ z)

theorem one_class {P Q B : Nat} {G : Nat → Prop} {xs : List (List Nat)}
    (h : Scale t x N l H J D) (hp : 0 < P) (hn : N ≤ B*P)
    (hd : d ≤ l) (hq : 2*((Q : Int)*Q) ≤ R d)
    (hc : ∀ i, G i → word t x i d ∈ xs) (z : Prop) :
    Fits (fun i => G i ∧ Class t x N l J P Q z i) (B*xs.length) := by
  apply fits_tag (fun i => i/P) (fun i => word t x i d) xs (Nat.le_refl _)
  · rintro i ⟨_,p,q,m,_⟩
    have hi := (match_bounds h m).1
    exact (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  · exact fun i hi => hc i hi.1
  · rintro i a ⟨_,p,q,m,hlo,hup,ht⟩ ⟨_,u,v,n,_,hup',ht'⟩ hia he hw
    have h1 := Int.mul_le_mul_of_nonneg_right hup (Int.le_of_lt n.reduced.1)
    have h2 := Int.mul_le_mul_of_nonneg_left hup' (by omega : 0 ≤ (Q : Int))
    have hh := spacing h m n hia hd (by omega) (ht.trans ht'.symm) hw
    have h3 := Nat.div_add_mod i P
    have h4 := Nat.div_add_mod a P
    have h5 := Nat.mod_lt a hp
    rw [he] at h3
    unfold dt at hh; omega


def budget (N D : Nat) (dict : Nat → List (List Nat)) : Nat → Nat
  | 0 => 0
  | r+1 => if 2*(2^(r+1)+1) ≤ D then 0 else
      budget N D dict r + 2*((N/2^r+1)*(dict (2*(r+1)+1)).length)

private theorem packed {G : Nat → Prop} (h : Scale t x N l H J D)
    (hD : 4 ≤ D) (dict : Nat → List (List Nat))
    (hc : ∀ d ≤ l, ∀ i, G i → word t x i d ∈ dict d)
    (r : Nat) (hr : 2*r+1 ≤ l) :
    Fits (fun i => G i ∧ ∃ p q, Match t x N l i p q ∧ q ≤ ((2^r : Nat) : Int))
      (budget N D dict r) := by
  induction r with
  | zero =>
    have hem : ∀ i, (∃ p q, Match t x N l i p q ∧ q ≤ ((2^0 : Nat) : Int)) → False := by
      rintro i ⟨p,q,m,hq⟩
      have := (match_bounds h m).2.2.2.1
      simp only [Nat.pow_zero,Int.natCast_one] at hq; omega
    exact ⟨fun _ => 0,fun i g => (hem i g.2).elim,fun i _ g => (hem i g.2).elim⟩
  | succ r ih =>
    rw [budget]
    split
    · rename_i hs
      have hem : ∀ i, (∃ p q, Match t x N l i p q ∧ q ≤ ((2^(r+1) : Nat) : Int)) → False := by
        rintro i ⟨p,q,m,hq⟩
        have := (match_bounds h m).2.2.2.1
        omega
      exact ⟨fun _ => 0,fun i g => (hem i g.2).elim,fun i _ g => (hem i g.2).elim⟩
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
        Match t x N l i p q ∧ ((2^r : Nat) : Int) ≤ q ∧ q ≤ ((2^(r+1) : Nat) : Int)) (by
          rintro i ⟨gi,p,q,m,hl,hu⟩
          by_cases htag : E t x i p q J = 0
          · exact Or.inl ⟨gi,p,q,m,hl,hu,by simp [htag]⟩
          · exact Or.inr ⟨gi,p,q,m,hl,hu,by simp [htag]⟩)
      apply fits_split (ih (by omega)) hz
      rintro i ⟨gi,p,q,m,hu⟩
      by_cases hle : q ≤ ((2^r : Nat) : Int)
      · exact Or.inl ⟨gi,p,q,m,hle⟩
      · exact Or.inr ⟨gi,p,q,m,by omega,hu⟩

/-- Any chosen set of starts is bounded using only the dictionaries seen at those starts. -/
theorem selected {G : Nat → Prop} (h : Scale t x N l H J D)
    (hD : 4 ≤ D) (dict : Nat → List (List Nat))
    (hc : ∀ d ≤ l, ∀ i, G i → word t x i d ∈ dict d)
    (hg : ∀ i, G i → i < N)
    (r : Nat) (hr : 2*r+1 ≤ l) (hn : N ≤ 2^r) :
    Fits G (budget N D dict r + (dict l).length) := by
  let Last := fun i => G i ∧ ∀ a, i < a → a < N → word t x i l ≠ word t x a l
  have hlast : Fits Last (dict l).length := by
    rw [← Nat.one_mul (dict l).length]
    apply fits_tag (fun _ => 0) (fun i => word t x i l) (dict l) (Nat.le_refl _)
      (fun _ _ => by decide) (fun i g => hc l (Nat.le_refl _) i g.1)
    exact fun i a g g' hia _ hw => g.2 a hia (hg a g'.1) hw
  apply fits_split (packed h hD dict hc r hr) hlast
  intro i gi
  by_cases h0 : ∃ a, i < a ∧ a < N ∧ word t x i l = word t x a l
  · obtain ⟨a,hia,ha,he⟩ := h0
    obtain ⟨p,q,hq,hqa,hs⟩ := reduce (u := dz t x i a) (show 0 < dt i a by unfold dt; omega)
    exact Or.inl ⟨gi,p,q,⟨hq,a,hia,ha,hqa,hs,he⟩,by unfold dt at hqa; omega⟩
  · exact Or.inr ⟨gi,fun a hia ha hw => h0 ⟨a,hia,ha,hw⟩⟩

end RumorH1.Bands
