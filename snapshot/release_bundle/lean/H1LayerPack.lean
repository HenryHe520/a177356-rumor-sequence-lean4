import H1Support

/-! A second packing direction. The terminal residue is fixed and the layer
varies. A half-word and a rank in an allowed list encode the layer. -/
namespace RumorH1.LayerPack
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Missing RumorH1.WeightLoss RumorH1.Branch RumorH1.Support
  RumorH1.FirstHit

private theorem double_mod (P : Nat) (X : List Nat) (w : Nat) :
    (doubleList X w).map (·%P) = (X.map (·%P)) ++
      (X.map (·%P)).map (fun x => (x+w%P)%P) := by
  simp only [doubleList,List.map_append,List.map_map,Function.comp_def,
    Nat.mod_add_mod,Nat.add_mod_mod]

private theorem sums_mod (P : Nat) (X Y W V : List Nat)
    (hx : X.map (·%P) = Y.map (·%P)) (hw : W.map (·%P) = V.map (·%P)) :
    (sums X W).map (·%P) = (sums Y V).map (·%P) := by
  induction W generalizing X Y V with
  | nil =>
    cases V with
    | nil => exact hx
    | cons => simp at hw
  | cons w W ih =>
    cases V with
    | nil => simp at hw
    | cons v V =>
      simp only [List.map_cons,List.cons.injEq] at hw
      apply ih _ _ V _ hw.2
      rw [double_mod,double_mod,hx,hw.1]

private theorem mass_mod (h r : Nat) (X : List Nat) :
    mass (X.map (·%2^h)) h r = mass X h r := by
  induction X with
  | nil => rfl
  | cons x X ih => simp only [List.map_cons,mass,ih,Nat.mod_add_mod]

theorem allowed_shift {A h : Nat} (ha : h ≤ A) (q : Nat) :
    allowed (A+q*2^h) h = allowed A h := by
  have hw : (weights (A+q*2^h) h).map (·%2^h) = (weights A h).map (·%2^h) := by
    unfold weights
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro j hj
    have hlt := List.mem_range.mp hj
    simp only [Function.comp_apply,weight]
    rw [show A+q*2^h-j = (A-j)+q*2^h by omega,Nat.mul_add,← Nat.mul_assoc,
        Nat.add_mul_mod_self_right]
  have he : ∀ r, freq (A+q*2^h) [0] h r = freq A [0] h r := by
    intro r
    unfold freq
    rw [← mass_mod h r (sums [0] (weights (A+q*2^h) h)),sums_mod _ _ [0] _ _ rfl hw,mass_mod]
  simp only [allowed,he]

/-- A certificate for arriving at residue r by a wrap at layer A+h.
The initial h steps are accounted for by membership in allowed A h. -/
structure Ticket (h r : Nat) where
  A : Nat
  x : Nat
  w : List Nat
  past : h ≤ A
  ok : x % 2^h ∈ allowed A h
  binary : Binary w
  len : w.length = h
  odd : Cw w % 2 = 1
  eqn : 2^h*x = Cw w*A + Dw w + r

def rank {h r : Nat} (a : Ticket h r) :=
  (allowed a.A h).idxOf (a.x % 2^h)

def key {h r : Nat} (a : Ticket h r) := (Cw a.w / 2, rank a)

theorem key_size {h r B : Nat} (a : Ticket h r) (hb : 1 ≤ B)
    (hh : 2^25*B*B*B*B ≤ h) :
    2*(key a).1 < 2^h ∧ B*(key a).2 < 2*2^h := by
  have hc := Cw_lt_pow _ a.binary
  rw [a.len] at hc
  have hi := List.idxOf_lt_length_of_mem a.ok
  have hlt := Nat.mul_lt_mul_of_pos_left hi hb
  have hle := allowed_bound a.past hb hh
  exact ⟨by unfold key; simp only; omega,Nat.lt_of_lt_of_le hlt hle⟩

private theorem index_inj {l : List Nat} {x y : Nat} (hx : x ∈ l) (hy : y ∈ l)
    (he : l.idxOf x = l.idxOf y) : x = y := by
  have hx' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have hy' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  simp only [he] at hx'
  exact hx'.symm.trans hy'

private theorem cop {c : Nat} (h : c%2 = 1) (d : Nat) : Nat.Coprime (2^d) c := by
  apply Nat.Coprime.pow_left
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec 2 c,h]
  decide

private theorem ordered_collision {h r : Nat} (a b : Ticket h r) (he : key a = key b)
    (hle : a.A ≤ b.A) : ∃ q, b.A = a.A + q * 2^(h+h) := by
  have h1 : Cw a.w/2 = Cw b.w/2 := congrArg Prod.fst he
  have h2 : rank a = rank b := congrArg Prod.snd he
  have hoa := a.odd
  have hob := b.odd
  have hw := Cw_inj (a.len.trans b.len.symm) a.binary b.binary (by omega)
  have hb := b.eqn
  rw [← hw] at hb
  have ha := a.eqn
  have hc := cop hoa h
  let d := b.A-a.A
  have hA : b.A = a.A+d := by unfold d; omega
  have hu : 2^h*b.x = 2^h*a.x+Cw a.w*d := by
    rw [hA,Nat.mul_add] at hb
    omega
  have hdiv : 2^h ∣ Cw a.w*d := by
    have e := Nat.dvd_sub (Nat.dvd_mul_right (2^h) b.x) (Nat.dvd_mul_right (2^h) a.x)
    rwa [hu,Nat.add_sub_cancel_left] at e
  obtain ⟨p,hp⟩ := hc.dvd_of_dvd_mul_left hdiv
  have hn : b.A = a.A+p*2^h := by rw [hA,hp,Nat.mul_comm (2^h)]
  have heq : allowed b.A h = allowed a.A h := by
    rw [hn,allowed_shift a.past]
  unfold rank at h2
  rw [heq] at h2
  have hok := b.ok
  rw [heq] at hok
  have hem := index_inj a.ok hok h2
  have hx : b.x = a.x+Cw a.w*p := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h)
    rw [hu,hp,Nat.mul_add]
    grind
  have hdx : 2^h ∣ Cw a.w*p := by
    rw [hx] at hem
    obtain ⟨i,j,hij⟩ := Nat.mod_eq_mod_iff.mp hem
    have hh := Nat.dvd_sub (Nat.dvd_mul_left (2^h) i) (Nat.dvd_mul_left (2^h) j)
    rwa [show i*2^h-j*2^h = Cw a.w*p by omega] at hh
  obtain ⟨q,hq⟩ := hc.dvd_of_dvd_mul_left hdx
  refine ⟨q,?_⟩
  rw [hn,hq,Nat.pow_add]
  grind

theorem key_injective_mod {h r : Nat} {a b : Ticket h r} (he : key a = key b) :
    (a.A+h)%2^(h+h) = (b.A+h)%2^(h+h) := by
  rcases Nat.le_total a.A b.A with hle|hle
  · obtain ⟨q,hq⟩ := ordered_collision a b he hle
    rw [hq,Nat.add_right_comm a.A _ h,Nat.add_mul_mod_self_right]
  · obtain ⟨q,hq⟩ := ordered_collision b a he.symm hle
    rw [hq,Nat.add_right_comm b.A _ h,Nat.add_mul_mod_self_right]


private theorem last_odd {A x h : Nat} (hh : 1 ≤ h) (hv : 0 < run A x (h-1))
    (hr : run A x h ≤ 1) : Cw (bits A x h) % 2 = 1 := by
  cases h with
  | zero => omega
  | succ k =>
    change 0 < run A x k at hv
    have he : bit (A+k) (run A x k) = 1 := by
      unfold bit
      split
      · rename_i hl
        rw [run,Nat.mod_eq_of_lt hl] at hr
        omega
      · rfl
    rw [bits_append A x k 1,Cw_append]
    simp only [bits, List.length_cons,List.length_nil,he,Cw,Nat.pow_zero]
    omega

theorem ticket_of_hit {t y S h r : Nat} (hy : y ≤ t) (hh : 1 ≤ h)
    (hs : t+h+h ≤ S) (hr : r ≤ 1)
    (hp : 0 < run t y (S-t-1)) (hv : run t y (S-t) = r) :
    ∃ a : Ticket h r, a.A+h = S := by
  let j := S-h-t
  let A := t+j
  let x := run t y j
  have he : A+h = S := by unfold A j; omega
  have hu : t+h ≤ A := by omega
  have hu' : x ≤ A := run_le_layer hy j
  have hm : x%2^h ∈ allowed A h := by
    have ha := late_mem hy hu
    rw [show A-t = j by unfold A; omega] at ha
    exact ha
  have hx : run A x h = r := by
    unfold A x
    rw [← run_add,show j+h = S-t by unfold j; omega,hv]
  have hz : 0 < run A x (h-1) := by
    unfold A x
    rw [← run_add,show j+(h-1) = S-t-1 by unfold j; omega]
    exact hp
  have hg := last_odd hh hz (show run A x h ≤ 1 by omega)
  have hf := run_affine A x h hu'
  refine ⟨⟨A,x,bits A x h,by omega,hm,bits_mem hu' h,bits_length _ _ _,hg,?_⟩,he⟩
  omega

def LongUnit (S : Nat) : Prop :=
  16 ≤ S ∧ ∃ t y, 2*t ≤ S ∧ y ≤ t ∧ run t y (S-t) = 1

theorem long_ticket {S h : Nat} (hu : LongUnit S) (hh : 1 ≤ h) (hs : 4*h ≤ S) :
    ∃ a : Ticket h 1, a.A+h = S := by
  obtain ⟨_,t,y,ht,hy,he⟩ := hu
  have hp : 0 < run t y (S-t-1) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have hn := zero_at_of_dies_of_le (d := S-t) hz (by omega)
    omega
  exact ticket_of_hit hy hh (by omega) (by decide) hp he

open RumorH1.ExitSieve RumorH1.SmallHit RumorH1.Synthesis

def LongUnitDies : Prop := ∀ S, LongUnit S → Dies S 1

theorem h1_iff_kept_long : AllDie ↔ KeptWord ∧ LongUnitDies := by
  constructor
  · intro ha
    refine ⟨(h1_iff_keptWord_and_unit.mp ha).1,?_⟩
    intro S h
    have := h.1
    exact ha S 1 (by decide) (by omega)
  · rintro ⟨hw,hu⟩
    apply h1_iff_kept.mpr
    intro t x hk
    have ht : 10 ≤ t := hk.1.1
    have hx : x ≤ t := hk.1.2.2.1
    obtain ⟨h,r,he⟩ := hw t x hk
    unfold posAt at he
    rw [show 2*t-t = t by omega,show 2*t = t+t by omega] at he
    obtain ⟨i,hi,_,hs⟩ := raw_forces_small (by omega) (run_le_layer hx t) he
    rw [← run_add] at hs
    by_cases hz : run t x (t+i) = 0
    · exact ⟨t+i,hz⟩
    have hone : run t x (t+i) = 1 := by omega
    have hl : LongUnit (t+(t+i)) :=
      ⟨by omega,t,x,by omega,hx,by rw [Nat.add_sub_cancel_left,hone]⟩
    obtain ⟨k,hzero⟩ := hu _ hl
    refine ⟨t+i+k,?_⟩
    rw [run_add t x (t+i) k,hone,hzero]

end RumorH1.LayerPack
