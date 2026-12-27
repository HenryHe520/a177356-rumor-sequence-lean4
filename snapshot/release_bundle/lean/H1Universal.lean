import H1Strict

/-! Any binary word occurs on a finite live unit trajectory in every layer class. -/
namespace RumorH1.Universal
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff
  RumorH1.Complexity

theorem drift (w : List Nat) (hw : ∀ b ∈ w, b = 0 ∨ b = 1) :
    Dw w + w.length + 2 ≤ 2*2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have hb := hw b (by simp)
    have h : ∀ a ∈ w, a = 0 ∨ a = 1 := fun a ha => hw a (by simp [ha])
    have := Cw_lt_pow w h
    specialize ih h
    simp only [Dw,List.length_cons,Nat.pow_succ]
    rcases hb with e|e <;> rw [e] <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega

theorem realize {T X : Nat} {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    (hx : X ≤ T) (hlo : Cw w*T+2*2^w.length ≤ 2^w.length*X)
    (hhi : 2^w.length*X < Cw w*T+T) :
    bits T X w.length = w ∧ w.length+2 ≤ run T X w.length := by
  let b := bits T X w.length
  have he : run T X w.length + Cw b*T + Dw b = 2^w.length*X := run_affine _ _ _ hx
  have hb : ∀ q ∈ b, q = 0 ∨ q = 1 := bits_mem hx _
  have hl : b.length = w.length := bits_length _ _ _
  have hd := drift b hb
  rw [hl] at hd
  have hr := run_le_layer hx w.length
  have hc : Cw b = Cw w := by
    rcases Nat.lt_trichotomy (Cw b) (Cw w) with h|h|h
    · have := Nat.mul_le_mul_right T h
      rw [Nat.succ_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right T h
      rw [Nat.succ_mul] at this; omega
  rw [hc] at he
  exact ⟨Cw_inj hl hb hw hc,by omega⟩

private theorem advance {T m : Nat} (h : 2^m ≤ T) :
    run T 1 m = 2^m := by
  induction m with
  | zero => simp [run]
  | succ m ih =>
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ m)
    rw [run,ih (by omega),Nat.mul_comm,← Nat.pow_succ,Nat.mod_eq_of_lt (by omega)]

private theorem offset (a B r : Nat) (hb : 1 ≤ B) (hr : r < B) :
    ∃ e, e < B ∧ (a+e)%B = r := by
  have ha := Nat.mod_lt a hb
  have h := Nat.div_add_mod a B
  by_cases hle : a%B ≤ r
  · refine ⟨r-a%B,by omega,?_⟩
    rw [show a+(r-a%B) = r+B*(a/B) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · refine ⟨B+r-a%B,by omega,?_⟩
    rw [show a+(B+r-a%B) = r+B*(a/B+1) by rw [Nat.mul_succ]; omega,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

private theorem choose_layer {P C X m B r : Nat}
    (hc : 1 ≤ C) (hp : C < P) (hb : 1 ≤ B) (hr : r < B)
    (hx : P*(m+B+4) ≤ X) :
    ∃ t, X ≤ t ∧ t%B = r ∧ C*(t+m)+2*P ≤ P*X ∧ P*X < C*(t+m)+(t+m) := by
  let Y := P*X-P*(B+3)
  let A := Y/C
  have hm := Nat.mul_le_mul_left P (show B+3 ≤ m+B+4 by omega)
  have hd : Y/C*C + Y%C = Y := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have he : Y = C*A+Y%C := by unfold A; rw [Nat.mul_comm]; omega
  have hmod := Nat.mod_lt Y hc
  have h0 := Nat.mul_le_mul_right X (show 1 ≤ P by omega)
  rw [Nat.one_mul] at h0
  have hY : P*X = C*A+Y%C+P*(B+3) := by
    have hs : Y+P*(B+3) = P*X := Nat.sub_add_cancel (by omega)
    omega
  have h1 := Nat.mul_le_mul_right X hp
  rw [Nat.succ_mul] at h1
  have h2 := Nat.mul_le_mul_right m (show C ≤ P by omega)
  have h3 : P*(m+B+4) = P*m+P*(B+3)+P := by grind
  have hA : X+m ≤ A := by
    apply Nat.le_of_mul_le_mul_left _ hc
    rw [Nat.mul_add]; omega
  obtain ⟨e,he',heq⟩ := offset (A-m) B r hb hr
  refine ⟨A-m+e,by omega,heq,?_⟩
  rw [show A-m+e+m = A+e by omega,Nat.mul_add C A e]
  have h4 := Nat.mul_le_mul (show C ≤ P by omega) (show e ≤ B by omega)
  have h5 : P*(B+3) = P*B+3*P := by grind
  omega


private theorem power_size {m : Nat} (hm : 4 ≤ m) : m*m ≤ 2^m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 3
    · subst m; decide
    have h' : 4 ≤ m := by omega
    specialize ih h'
    have := Nat.mul_le_mul_right m h'
    rw [Nat.pow_succ]; grind

/-- At every sufficiently late offset, any prescribed finite word after the
first 1 is possible from some unit start in a prescribed arithmetic progression. -/
theorem unit_word_general {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    {B r m : Nat} (hb : 1 ≤ B) (hr : r < B)
    (hm : 2^(w.length+1)*(m+B+4) ≤ 2^m) :
    ∃ t, 2^m ≤ t ∧ t%B = r ∧ run t 1 m = 2^m ∧
      bits (t+m) (run t 1 m) (w.length+1) = 1::w ∧
      word t 1 (m+1) w.length = w ∧ w.length+3 ≤ run t 1 (m+(w.length+1)) := by
  let u := 1::w
  have hu : ∀ b ∈ u, b = 0 ∨ b = 1 := by
    intro b h
    rcases List.mem_cons.mp h with he|he
    · exact Or.inr he
    · exact hw b he
  have hc : 1 ≤ Cw u := by
    have := Nat.two_pow_pos w.length
    simp only [u,Cw,Nat.one_mul]; omega
  have hs : 2^u.length*(m+B+4) ≤ 2^m := hm
  obtain ⟨t,ht,htr,hl,hh⟩ := choose_layer hc (Cw_lt_pow u hu) hb hr hs
  obtain ⟨hbits,hrun⟩ := realize hu (by omega : 2^m ≤ t+m) hl hh
  have ha := advance ht
  refine ⟨t,ht,htr,ha,?_,?_,?_⟩
  · rw [ha]; exact hbits
  · change bits (t+m) (2^m) (w.length+1) = 1::w at hbits
    rw [Nat.add_comm w.length 1,bits_append _ _ 1 w.length] at hbits
    simp only [bits,List.cons_append,List.nil_append,List.cons.injEq] at hbits
    unfold word
    rw [← Nat.add_assoc,run_add,ha]
    exact hbits.2
  · rw [run_add,ha]; exact hrun

private theorem free_double {T x h : Nat} (hx : 2^h*x ≤ T) :
    run T x h = 2^h*x := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at hx ⊢
    rw [run,ih (by omega),Nat.mod_eq_of_lt (by omega)]

theorem unit_history {t h : Nat} (ht : 2*h+3 ≤ t)
    (hr : t % 2^(h+1) = 2^(h+1)-1) :
    ∃ y, 1 ≤ y ∧ y ≤ t-(h+1) ∧ run (t-(h+1)) y (h+1) = 1 := by
  let y := t / 2^(h+1)+1
  have hh := Nat.div_add_mod t (2^(h+1))
  have hp := Nat.two_pow_pos (h+1)
  have he : 2^(h+1)*y = t+1 := by
    unfold y; rw [Nat.mul_succ]; omega
  rw [Nat.pow_succ,Nat.mul_comm (2^h) 2,Nat.mul_assoc] at he
  have hle := Nat.mul_le_mul_right y (show 1 ≤ 2^h from Nat.two_pow_pos _)
  rw [Nat.one_mul] at hle
  refine ⟨y,Nat.succ_pos _,by omega,?_⟩
  rw [run,free_double (by omega : 2^h*y ≤ t-(h+1)),he,
    show t-(h+1)+h+1 = t by omega,Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]



theorem unit_word {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    {B r m : Nat} (hb : 1 ≤ B) (hr : r < B)
    (hm : 2*(w.length+1)+B+4 ≤ m) :
    ∃ t, 2^m ≤ t ∧ t%B = r ∧ run t 1 m = 2^m ∧
      bits (t+m) (run t 1 m) (w.length+1) = 1::w ∧
      word t 1 (m+1) w.length = w ∧ w.length+3 ≤ run t 1 (m+(w.length+1)) := by
  apply unit_word_general hw hb hr
  let k := m-(w.length+1)
  have hk : 4 ≤ k := by unfold k; omega
  have h1 : m+B+4 ≤ 2*k := by unfold k; omega
  have h2 := Nat.mul_le_mul_right k (show 2 ≤ k by omega)
  have h3 := power_size hk
  have h4 := Nat.mul_le_mul_left (2^(w.length+1)) (show m+B+4 ≤ 2^k by omega)
  rw [← Nat.pow_add,show w.length+1+k=m by unfold k; omega] at h4
  exact h4

/-- The unit can itself have an actual positive history of prescribed length.
The offset m may be taken linear in the history and word lengths. -/
theorem history_and_word {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    (h m : Nat) (hm : h+2*w.length+8 ≤ m) :
    ∃ t y, 2^m ≤ t ∧ t%2^(h+1) = 2^(h+1)-1 ∧
      1 ≤ y ∧ y ≤ t-(h+1) ∧ run (t-(h+1)) y (h+1) = 1 ∧
      run t 1 m = 2^m ∧ word t 1 (m+1) w.length = w ∧
      w.length+3 ≤ run t 1 (m+(w.length+1)) := by
  let k := m-(w.length+1)-1
  have hk : 6 ≤ k := by unfold k; omega
  have h0 := Nat.pow_le_pow_right (by decide : 0 < 2) (show h+1 ≤ k by unfold k; omega)
  have h1 := Nat.mul_le_mul_right k (show 3 ≤ k by omega)
  have h2 := power_size (by omega : 4 ≤ k)
  have h3 : m+4 ≤ 3*k := by unfold k; omega
  have h4 : m+2^(h+1)+4 ≤ 2^(k+1) := by rw [Nat.pow_succ]; omega
  have h5 := Nat.mul_le_mul_left (2^(w.length+1)) h4
  rw [← Nat.pow_add,show w.length+1+(k+1)=m by unfold k; omega] at h5
  have hp := Nat.two_pow_pos (h+1)
  obtain ⟨t,ht,hr,ha,_,hw',hl⟩ := unit_word_general hw hp
    (show 2^(h+1)-1 < 2^(h+1) by omega) h5
  have h6 := power_size (show 4 ≤ m by omega)
  have h7 := Nat.mul_le_mul_right m (show 2 ≤ m by omega)
  obtain ⟨y,hy,hy',hy''⟩ := unit_history (by omega : 2*h+3 ≤ t) hr
  exact ⟨t,y,ht,hr,hy,hy',hy'',ha,hw',hl⟩

end RumorH1.Universal
