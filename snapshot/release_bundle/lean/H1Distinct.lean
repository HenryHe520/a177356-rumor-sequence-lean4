import H1Rounding
namespace RumorH1.Distinct
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity RumorH1.Four RumorH1.Grid RumorH1.Bands RumorH1.Rounding

variable {t x N l H J D i a b d : Nat} {p q : Int}


private theorem endpoints (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hab : a ≤ b) (hb : b ≤ D+J) :
    (E t x i p q a = 0 → E t x i p q b = 0) ∧
    (E t x i p q a = q → E t x i p q b = q) := by
  let k := b-a
  have he : E t x i p q b = R k*E t x i p q a - q*(Cw (word t x (i+a) k) : Int) := by
    have := advance t x i p q a k
    rw [show a+k=b by unfold k; omega] at this
    exact this
  have hc := Cw_lt_pow (word t x (i+a) k) (bits_mem (run_le_layer h.valid _) _)
  rw [show (word t x (i+a) k).length = k from bits_length _ _ _] at hc
  have hq := m.reduced.1
  have hl := range_step h m hb
  have h0 := Int.mul_nonneg (by omega : 0 ≤ q)
    (show 0 ≤ (Cw (word t x (i+a) k) : Int) by omega)
  have h1 := Int.mul_le_mul_of_nonneg_left
    (show (Cw (word t x (i+a) k) : Int)+1 ≤ R k by unfold R; omega) (by omega : 0 ≤ q)
  rw [Int.mul_add,Int.mul_one,Int.mul_comm q (R k)] at h1
  constructor
  · intro hh; rw [hh,Int.mul_zero] at he; omega
  · intro hh; rw [hh] at he; omega

theorem injective_E (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hab : a < b) (hb : b ≤ D) : E t x i p q a ≠ E t x i p q b := by
  intro he
  obtain ⟨hi,hq,hqn,_,hw⟩ := match_bounds h m
  have hs := h.size
  have hd := h.room
  have h1 := hw (a+(J+J)) (by omega)
  have h2 := hw (b+(J+J)) (by omega)
  rw [advance,he] at h1
  rw [advance] at h2
  have ht : E t x i p q (a+J) = 0 ↔ E t x i p q (b+J) = 0 := by
    have h3 := range_step h m (by omega : a+J ≤ D+J)
    have h4 := endpoints h m (by omega : a+J ≤ b+J) (by omega)
    refine ⟨h4.1,?_⟩
    intro hz
    have hn : E t x i p q (a+J) ≠ q := by intro h'; have := h4.2 h'; omega
    have hm : q*((Cw (word t x (i+b) J) : Int)-(Cw (word t x (i+a) J) : Int)) =
        E t x i p q (a+J) := by
      rw [advance] at hz
      rw [advance,he,Int.mul_sub]; unfold E at hz ⊢; omega
    have hh := small_multiple hq hm (by omega)
    rw [hh,Int.mul_zero] at hm; omega
  rw [advance,advance,he] at ht
  have hint := same_I h.valid ⟨hq,by omega⟩ (by omega : t+(i+a)+(J+J) ≤ H)
    (by omega : t+(i+b)+(J+J) ≤ H) h.lower h1 h2 ht
  have he' : E t x (i+a) (E t x i p q b) q (b-a) = E t x i p q b := by
    rw [← he,← advance,show a+(b-a)=b by omega,he]
  apply no_repeat h.valid (h.live (i+a) (by omega)) hq (by omega : 1 ≤ b-a) he'
  rw [show i+a+(b-a) = i+b by omega]
  exact hint

theorem distinct_short (h : Scale t x N l H J D) (m : Match t x N l i p q)
    (hab : a < b) (hb : b ≤ D) (hd : b+d ≤ D+J) (hq : q < R d) :
    word t x (i+a) d ≠ word t x (i+b) d := by
  intro hw
  have ha' := range_step h m (by omega : a+d ≤ D+J)
  have hb' := range_step h m hd
  have hpos := m.reduced.1
  have hh := small_multiple (show 0 < R d by omega)
    (z := E t x i p q a - E t x i p q b)
    (w := E t x i p q (a+d) - E t x i p q (b+d))
    (by rw [advance,advance,Int.mul_sub]; unfold E; rw [hw]; omega) (by omega)
  exact injective_E h m hab hb (by omega)

theorem odd_part_bound (h : Scale t x N l H J D) (m : Match t x N l i p q)
    {r : Nat} (hr : q = R a * r) : D ≤ a+r := by
  have hp := m.reduced.1
  have hpos : 0 < r := by
    by_cases hz : r = 0
    · rw [hz,Int.natCast_zero,Int.mul_zero] at hr; omega
    omega
  apply Nat.le_of_not_gt
  intro hn
  let U := t+i+a+1
  let e := (r-1)-(U-1)%r
  have h1 := Nat.mod_lt (U-1) hpos
  have h2 := Nat.div_add_mod (U-1) r
  have h3 : U+e = r*((U-1)/r+1) := by
    have hu : 1 ≤ U := by unfold U; omega
    rw [Nat.mul_succ]; unfold e; omega
  have he : e < r := by unfold e; omega
  apply no_multiple h m (by omega : a+e+1 < D)
  refine ⟨(((U-1)/r+1 : Nat) : Int)*R e,?_⟩
  rw [hr,show (t : Int)+(i+(a+e) : Nat)+1 = ((U+e : Nat) : Int) by unfold U; omega,
    h3,Int.natCast_mul,show R (a+e) = R a*R e by unfold R; rw [Nat.pow_add,Int.natCast_mul]]
  grind

end RumorH1.Distinct
