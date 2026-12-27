import H1Prices

/-! Exact rounding forced by a repeated factor, using the reduced slope. -/
namespace RumorH1.Rounding
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity RumorH1.Four RumorH1.Grid RumorH1.Bands

variable {t x N l H J D i k : Nat} {p q : Int}

def B (t x i : Nat) (p q : Int) (k : Nat) : Int :=
  I t x (i+k) (E t x i p q k) q - E t x i p q k

theorem step_B (hx : x ≤ t) (i k : Nat) (p q : Int) :
    B t x i p q (k+1) = 2*B t x i p q k - E t x i p q (k+1) := by
  have he := shift_I hx (i+k) (E t x i p q k) q 1
  have hd : Dw (word t x (i+k) 1) = Cw (word t x (i+k) 1) := by
    simp [word,bits,Dw,Cw]
  have hr : R 1 = 2 := by decide
  unfold B
  rw [← Nat.add_assoc i k,advance,he,hd,hr]
  generalize E t x i p q k = u
  unfold E
  rw [hr]; grind

theorem range_step (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k ≤ D+J) : 0 ≤ E t x i p q k ∧ E t x i p q k ≤ q := by
  obtain ⟨_,hq,_,_,hb⟩ := match_bounds h m
  have := h.room
  have := h.lower
  exact range_E h.valid hq (by omega : (H : Int) < R J) (hb _ (by omega))

private theorem expand (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k ≤ D) {a : Nat} (ha : a ≤ J) :
    B t x i p q (k+a) ≤ R a*B t x i p q k ∧
    q-B t x i p q (k+a) ≤ R a*(q-B t x i p q k) := by
  induction a with
  | zero => simp [R]
  | succ a ih =>
    obtain ⟨h1,h2⟩ := ih (by omega)
    have he := range_step h m (show k+a+1 ≤ D+J by omega)
    have hr : R (a+1) = 2*R a := by
      unfold R; rw [Nat.pow_succ,Int.natCast_mul]; grind
    rw [Nat.add_succ,step_B h.valid,hr,Int.mul_assoc,Int.mul_assoc 2 (R a)]
    omega

theorem closed (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k ≤ D) : 0 ≤ B t x i p q k ∧ B t x i p q k ≤ q := by
  obtain ⟨hi,hq,hqn,_,hb⟩ := match_bounds h m
  have hs := h.size
  have hr := h.room
  have hl := h.lower
  have h1 := hb (k+J+J) (by omega)
  rw [advance] at h1
  have h2 := bound_I h.valid (show 0 < q ∧ q ≤ H by omega)
    (by omega : t+(i+(k+J))+J ≤ H) (by omega : (H : Int) < R J) h1
  have h3 := range_step h m (show k+J ≤ D+J by omega)
  have h4 : -2*(H : Int) ≤ B t x i p q (k+J) ∧ B t x i p q (k+J) ≤ 4*(H : Int) := by
    unfold B; omega
  obtain ⟨h5,h6⟩ := expand h m hk (Nat.le_refl J)
  have hp : 0 ≤ R J := by omega
  constructor
  · apply Int.le_of_not_gt; intro hn
    have hh := Int.mul_le_mul_of_nonneg_left (show B t x i p q k ≤ -1 by omega) hp
    rw [Int.mul_neg,Int.mul_one] at hh; omega
  · apply Int.le_of_not_gt; intro hn
    have hh := Int.mul_le_mul_of_nonneg_left (show q-B t x i p q k ≤ -1 by omega) hp
    rw [Int.mul_neg,Int.mul_one] at hh; omega

theorem slope_open (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k < D) : 0 < E t x i p q k ∧ E t x i p q k < q := by
  obtain ⟨hi,hq,_,_,_⟩ := match_bounds h m
  have hp := h.live (i+k) (by omega)
  have hu := run_le_layer h.valid (i+k)
  have he := range_step h m (show k ≤ D+J by omega)
  have hf := range_step h m (show k+1 ≤ D+J by omega)
  have hb := closed h m (by omega : k ≤ D)
  have hc := closed h m (show k+1 ≤ D by omega)
  rw [step_B h.valid] at hc
  constructor
  · apply Int.lt_of_not_ge
    intro hn
    have hh : E t x i p q k = 0 := by omega
    have hz : E t x i p q (k+1) ≤ 0 := by
      rw [advance,hh]; unfold E
      have := Int.mul_nonneg (by omega : 0 ≤ q)
        (show 0 ≤ (Cw (word t x (i+k) 1) : Int) by omega)
      rw [Int.mul_zero]; omega
    have hw := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ run t x (i+k) by omega)
      (show 0 ≤ q by omega)
    rw [Int.mul_one] at hw
    unfold B I at hc
    rw [hh,Int.mul_zero] at hc
    omega
  · apply Int.lt_of_not_ge
    intro hn
    have hh : E t x i p q k = q := by omega
    have hw := Int.mul_le_mul_of_nonneg_left
      (show (run t x (i+k) : Int) ≤ (t : Int)+(i+k : Nat) by omega) (show 0 ≤ q by omega)
    rw [Int.mul_comm q ((t : Int)+(i+k : Nat))] at hw
    unfold B I at hb
    rw [hh] at hb
    omega


theorem rounding (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) :
    let T := (t : Int)+(i+k : Nat)+1
    let e := E t x i p q k
    T*e < q*(run t x (i+k) : Int) ∧ q*(run t x (i+k) : Int) < T*e+q := by
  have he := slope_open h m hk
  have hb := closed h m (by omega : k+1 ≤ D)
  rw [step_B h.valid] at hb
  unfold B I at hb
  dsimp only
  rw [Int.add_mul,Int.one_mul]; omega

theorem edge_bound (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) :
    let T := (t : Int)+(i+k : Nat)+1
    let z := (run t x (i+k) : Int)
    T < q*z ∧ T < q*(T+1-z) := by
  intro T z
  have he := slope_open h m (by omega : k < D)
  have h1 := rounding h m hk
  change T*E t x i p q k < q*z ∧ q*z < T*E t x i p q k+q at h1
  have ht : 0 ≤ T := by unfold T; omega
  have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ E t x i p q k by omega) ht
  have h3 := Int.mul_le_mul_of_nonneg_left (show E t x i p q k+1 ≤ q by omega) ht
  rw [Int.mul_one] at h2
  rw [Int.mul_add,Int.mul_one,Int.mul_comm T q] at h3
  rw [Int.mul_sub,Int.mul_add,Int.mul_one]; omega

theorem unit_gap (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) (hz : run t x (i+k) = 1) :
    (t : Int)+(i+k : Nat)+1 < q := by
  have hh := (edge_bound h m hk).1
  rw [hz] at hh; simpa using hh

theorem no_multiple (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hk : k+1 < D) : ¬ q ∣ ((t : Int)+(i+k : Nat)+1)*R k := by
  rintro ⟨u,hu⟩
  let T := (t : Int)+(i+k : Nat)+1
  let C := (Cw (word t x i k) : Int)
  have he : T * E t x i p q k = q*(u*p-T*C) := by
    change T * R k = q*u at hu
    unfold E
    change T*(R k*p-q*C) = _
    rw [Int.mul_sub,← Int.mul_assoc,hu]; grind
  have hb := rounding h m hk
  change T*E t x i p q k < _ ∧ _ < T*E t x i p q k + q at hb
  rw [he] at hb
  have hq := m.reduced.1
  have h1 := Int.lt_of_mul_lt_mul_left hb.1 (by omega : 0 ≤ q)
  have h3 : q*(run t x (i+k) : Int) < q*(u*p-T*C+1) := by
    rw [Int.mul_add,Int.mul_one]; exact hb.2
  have h4 := Int.lt_of_mul_lt_mul_left h3 (by omega : 0 ≤ q)
  omega

end RumorH1.Rounding
