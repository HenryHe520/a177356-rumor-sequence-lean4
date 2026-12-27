import H1Excursion

/-! Integer estimates for a repeated factor. No real logarithms or division. -/
namespace RumorH1.Grid
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity RumorH1.Four RumorH1.Universal

def R (k : Nat) : Int := ((2^k : Nat) : Int)
def E (t x i : Nat) (p q : Int) (k : Nat) : Int :=
  R k*p - q*(Cw (word t x i k) : Int)
def I (t x i : Nat) (p q : Int) : Int :=
  q*(run t x i : Int) - ((t : Int)+i)*p

variable {t x i j k l H J : Nat} {p q : Int}

theorem advance (t x i : Nat) (p q : Int) (k l : Nat) :
    E t x i p q (k+l) = E t x (i+k) (E t x i p q k) q l := by
  have he : word t x i (k+l) = word t x i k ++ word t x (i+k) l := by
    unfold word
    rw [bits_append _ _ k l,← run_add,Nat.add_assoc]
  have hl : (word t x (i+k) l).length = l := bits_length _ _ _
  unfold E R
  rw [he,Cw_append,hl,Nat.pow_add]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

theorem shift_I (hx : x ≤ t) (i : Nat) (p q : Int) (k : Nat) :
    I t x (i+k) (E t x i p q k) q =
      R k*I t x i p q - q*(Dw (word t x i k) : Int) - k*E t x i p q k := by
  have hf := congrArg (fun z : Int => q*z) (affine hx i k)
  unfold I E R
  simp only [Int.natCast_add]
  grind

theorem range_E (hx : x ≤ t) (hq : 0 < q)
    (hh : (H : Int) < R l)
    (hb : -(H : Int) ≤ E t x i p q (k+l) ∧ E t x i p q (k+l) ≤ H) :
    0 ≤ E t x i p q k ∧ E t x i p q k ≤ q := by
  have hc : Cw (word t x (i+k) l) < 2^l := by
    have h := Cw_lt_pow (word t x (i+k) l) (bits_mem (run_le_layer hx _) _)
    rw [show (word t x (i+k) l).length = l from bits_length _ _ _] at h
    exact h
  rw [advance] at hb
  simp only [E] at hb ⊢
  have hpos : 0 ≤ R l := by omega
  have hlo := Int.mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ (Cw (word t x (i+k) l) : Int))
  constructor
  · apply Int.le_of_not_gt; intro hn
    have h := Int.mul_le_mul_of_nonneg_left (show E t x i p q k ≤ -1 by unfold E; omega) hpos
    rw [Int.mul_neg,Int.mul_one] at h
    unfold E at h; omega
  · apply Int.le_of_not_gt; intro hn
    have h := Int.mul_le_mul_of_nonneg_left (show q+1 ≤ E t x i p q k by unfold E; omega) hpos
    have hu := Int.mul_le_mul_of_nonneg_left
      (show (Cw (word t x (i+k) l) : Int) ≤ R l by unfold R; omega) (by omega : 0 ≤ q)
    rw [Int.mul_add,Int.mul_one,Int.mul_comm (R l) q] at h
    unfold E at h; omega

theorem match_bound (hx : x ≤ t) (hgap : 0 < q ∧ q ≤ dt i j)
    (hs : q*dz t x i j = dt i j*p)
    (hw : word t x i l = word t x j l)
    (hh : t+j+l ≤ H) (hk : k ≤ l) :
    -(H : Int) ≤ E t x i p q k ∧ E t x i p q k ≤ H := by
  have hd := diff hx (show word t x i k = word t x j k from bits_prefix_eq hk hw)
  have he : dt i j * E t x i p q k = q * dz t x (i+k) (j+k) := by
    unfold E R
    have := congrArg (fun z : Int => ((2^k : Nat) : Int)*z) hs
    grind
  have hl : -(H : Int) ≤ dz t x (i+k) (j+k) ∧ dz t x (i+k) (j+k) ≤ H := by
    have := run_le_layer hx (i+k)
    have := run_le_layer hx (j+k)
    unfold dt at hgap
    unfold dz; omega
  have hd' : 0 < dt i j := by omega
  have ha := Int.mul_le_mul_of_nonneg_right hgap.2 (by omega : 0 ≤ (H : Int))
  have h1 := Int.mul_le_mul_of_nonneg_left hl.1 (by omega : 0 ≤ q)
  have h2 := Int.mul_le_mul_of_nonneg_left hl.2 (by omega : 0 ≤ q)
  rw [Int.mul_neg] at h1
  constructor
  · apply Int.le_of_mul_le_mul_left _ hd'
    rw [Int.mul_neg]; omega
  · apply Int.le_of_mul_le_mul_left _ hd'
    omega


theorem bound_I (hx : x ≤ t) (hq : 0 < q ∧ q ≤ H)
    (hs : t+i+J ≤ H) (hh : (H : Int) < R J)
    (hb : -(H : Int) ≤ E t x i p q J ∧ E t x i p q J ≤ H) :
    -(H : Int) ≤ I t x i p q ∧ I t x i p q ≤ 4*(H : Int) := by
  have he : R J*I t x i p q = q*(run t x (i+J) : Int) -
      ((t : Int)+i)*E t x i p q J + q*(Dw (word t x i J) : Int) := by
    have ha := shift_I hx i p q J
    unfold I at *
    simp only [Int.natCast_add] at ha
    grind
  have hd := drift (word t x i J) (bits_mem (run_le_layer hx _) _)
  rw [show (word t x i J).length = J from bits_length _ _ _] at hd
  have hr : 0 < R J := by omega
  have ht : 0 ≤ (t : Int)+i := by omega
  have hH : 0 ≤ (H : Int) := by omega
  have ht' := Int.mul_le_mul_of_nonneg_right (show (t : Int)+i ≤ R J by omega) hH
  have h1 := Int.mul_le_mul_of_nonneg_left hb.1 ht
  have h2 := Int.mul_le_mul_of_nonneg_left hb.2 ht
  rw [Int.mul_neg] at h1
  have h3 := Int.mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ (run t x (i+J) : Int))
  have h4 := Int.mul_nonneg (by omega : 0 ≤ q) (by omega : 0 ≤ (Dw (word t x i J) : Int))
  have h5 := Int.mul_le_mul_of_nonneg_right hq.2 (by omega : 0 ≤ (run t x (i+J) : Int))
  have h6 := Int.mul_le_mul_of_nonneg_left
    (show (run t x (i+J) : Int) ≤ R J by have := run_le_layer hx (i+J); omega) hH
  have h7 := Int.mul_le_mul_of_nonneg_right hq.2 (by omega : 0 ≤ (Dw (word t x i J) : Int))
  have h8 := Int.mul_le_mul_of_nonneg_left
    (show (Dw (word t x i J) : Int) ≤ 2*R J by unfold R; omega) hH
  rw [Int.mul_comm (H : Int) (R J)] at h6
  rw [Int.mul_left_comm,Int.mul_comm (H : Int) (R J)] at h8
  constructor
  · apply Int.le_of_mul_le_mul_left _ hr; rw [Int.mul_neg]; omega
  · apply Int.le_of_mul_le_mul_left _ hr; rw [Int.mul_left_comm]; omega

theorem same_I (hx : x ≤ t) (hq : 0 < q ∧ q ≤ H)
    (hi : t+i+(J+J) ≤ H) (hj : t+j+(J+J) ≤ H) (hl : 5*(H : Int) < R J)
    (hb : -(H : Int) ≤ E t x i p q (J+J) ∧ E t x i p q (J+J) ≤ H)
    (hc : -(H : Int) ≤ E t x j p q (J+J) ∧ E t x j p q (J+J) ≤ H)
    (tag : E t x i p q J = 0 ↔ E t x j p q J = 0) :
    I t x i p q = I t x j p q := by
  have hJ : (H : Int) < R J := by omega
  have ha := range_E hx hq.1 hJ hb
  have hd := range_E hx hq.1 hJ hc
  have he : word t x i J = word t x j J := by
    have hmul : q*((Cw (word t x i J) : Int)-(Cw (word t x j J) : Int)) =
        E t x j p q J - E t x i p q J := by rw [Int.mul_sub]; unfold E; omega
    have hz := small_multiple hq.1 hmul (by omega)
    apply Cw_inj
    · unfold word; rw [bits_length,bits_length]
    · exact bits_mem (run_le_layer hx _) _
    · exact bits_mem (run_le_layer hx _) _
    · omega
  have he' : E t x i p q J = E t x j p q J := by unfold E; rw [he]
  rw [advance] at hb hc
  have h1 := bound_I hx hq (by omega : t+(i+J)+J ≤ H) hJ hb
  have h2 := bound_I hx hq (by omega : t+(j+J)+J ≤ H) hJ hc
  rw [shift_I hx] at h1 h2
  rw [he,he'] at h1
  have hz := small_multiple (show 0 < R J by omega)
    (z := I t x i p q-I t x j p q)
    (w := R J*I t x i p q-R J*I t x j p q)
    (by rw [Int.mul_sub]) (by omega)
  omega


theorem no_repeat (hx : x ≤ t) (hp : 1 ≤ run t x i)
    (hq : 0 < q) (hk : 1 ≤ k)
    (he : E t x i p q k = p) (hi : I t x i p q = I t x (i+k) p q) : False := by
  have hd : q * dz t x i (i+k) = dt i (i+k)*p := by
    unfold I at hi
    simp only [Int.natCast_add] at hi
    unfold dz dt
    simp only [Int.natCast_add]
    grind
  apply predicted_ne hx hk hp
  apply Int.eq_of_mul_eq_mul_left (show q ≠ 0 by omega)
  unfold E R at he
  unfold predicted
  have h1 := congrArg (fun z : Int => ((2^k : Nat) : Int)*z) hd
  have h2 := congrArg (fun z : Int => dt i (i+k)*z) he
  grind

theorem denominator_bound {Q D : Nat} (hx : x ≤ t)
    (hp : ∀ a, i ≤ a → a ≤ i+D → 1 ≤ run t x a)
    (hg : 0 < (Q : Int) ∧ (Q : Int) ≤ dt i j)
    (hs : (Q : Int)*dz t x i j = dt i j*p)
    (hw : word t x i l = word t x j l)
    (ht : t+j+l ≤ H) (hl : 5*(H : Int) < R J)
    (hd : D+(J+J) ≤ l) : D < 2*(Q+1) := by
  apply Nat.lt_of_not_ge
  intro hn
  have hQ : 0 < (Q : Int) ∧ (Q : Int) ≤ H := by unfold dt at hg; omega
  have hij : i < j := by unfold dt at hg; omega
  let e := E t x i p (Q : Int)
  let M := 2*(Q+1)
  let f := fun a => 2*(e a).toNat + (if e (a+J) = 0 then 1 else 0)
  have hr : ∀ a ≤ M, 0 ≤ e a ∧ e a ≤ Q := by
    intro a ha
    exact range_E hx hg.1 (by omega : (H : Int) < R J)
      (match_bound hx hg hs hw ht (by unfold M at ha; omega : a+J ≤ l))
  have hf : ∀ a ≤ M, f a < M := by
    intro a ha
    have := hr a ha
    unfold f M; split <;> omega
  obtain ⟨a,b,hab,hb,he⟩ := pigeonhole_nat M f hf
  have ha : a ≤ M := by omega
  have hr1 := hr a ha
  have hr2 := hr b hb
  have hsame : e a = e b ∧ (e (a+J) = 0 ↔ e (b+J) = 0) := by
    unfold f at he
    split at he <;> split at he <;> omega
  have hb' : b ≤ D := Nat.le_trans hb hn
  have ha' := match_bound hx hg hs hw ht (by omega : a+(J+J) ≤ l)
  have hb'' := match_bound hx hg hs hw ht (by omega : b+(J+J) ≤ l)
  unfold e at hsame
  rw [advance,hsame.1] at ha'
  rw [advance] at hb''
  have htag := hsame.2
  rw [advance,advance,hsame.1] at htag
  have hi := same_I hx hQ (by omega : t+(i+a)+(J+J) ≤ H)
    (by omega : t+(i+b)+(J+J) ≤ H) hl ha' hb'' htag
  have he' : E t x (i+a) (E t x i p Q b) Q (b-a) = E t x i p Q b := by
    rw [← hsame.1,← advance,show a+(b-a)=b by omega,hsame.1]
  apply no_repeat hx (hp (i+a) (by omega) (by omega)) hg.1 (by omega : 1 ≤ b-a) he'
  rw [show i+a+(b-a) = i+b by omega]
  exact hi

end RumorH1.Grid
