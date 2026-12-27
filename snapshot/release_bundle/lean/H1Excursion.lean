import H1Universal
namespace RumorH1.Excursion
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.Complexity RumorH1.SmallHit
  RumorH1.Universal

private theorem upper (T X i d : Nat) : run T X (i+d) ≤ 2^d * run T X i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc,Nat.add_succ,run]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul_left 2 ih)

theorem clear_word {w : List Nat} (hw : ∀ b ∈ w, b = 0 ∨ b = 1)
    (h m : Nat) (hm : h+2*w.length+10 ≤ m) :
    ∃ t y, 2^m ≤ t ∧ t%2^(h+1) = 2^(h+1)-1 ∧
      1 ≤ y ∧ y ≤ t-(h+1) ∧ run (t-(h+1)) y (h+1) = 1 ∧
      word t 1 (m+1) w.length = w ∧ ClearBefore t 1 (m+1+w.length+1) := by
  have hw' : ∀ b ∈ w++[1], b = 0 ∨ b = 1 := by
    intro b hb
    rcases List.mem_append.mp hb with e|e
    · exact hw b e
    · exact Or.inr (List.mem_singleton.mp e)
  obtain ⟨t,y,ht,hr,hy,hy',he,ha,hb,_⟩ := history_and_word hw' h m (by simp; omega)
  have hb' : word t 1 (m+1) w.length ++ word t 1 (m+1+w.length) 1 = w++[1] := by
    rw [List.length_append,List.length_singleton] at hb
    unfold word at hb ⊢
    rw [bits_append _ _ w.length 1,← run_add,Nat.add_assoc t (m+1)] at hb
    exact hb
  obtain ⟨hw0,hd⟩ := List.append_inj hb' (bits_length _ _ _)
  refine ⟨t,y,ht,hr,hy,hy',he,hw0,?_⟩
  intro i hi hi'
  apply Nat.lt_of_not_ge
  intro hsmall
  by_cases h : i ≤ m
  · have hu := upper t 1 i (m-i)
    rw [show i+(m-i) = m by omega,ha] at hu
    have h1 := Nat.mul_le_mul_left (2^(m-i)) hsmall
    rw [Nat.mul_one] at h1
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show m-i+1 ≤ m by omega)
    rw [Nat.pow_succ] at h2
    have := Nat.two_pow_pos (m-i)
    omega
  · let a := m+1+w.length
    have hu := upper t 1 i (a-i)
    rw [show i+(a-i) = a by unfold a; omega] at hu
    have h1 := Nat.mul_le_mul_left (2^(a-i)) hsmall
    rw [Nat.mul_one] at h1
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (show a-i+1 ≤ m by unfold a; omega)
    rw [Nat.pow_succ] at h2
    have hz : 2*run t 1 a < t+a+1 := by omega
    change bits (t+a) (run t 1 a) 1 = [1] at hd
    simp [bits,bit,hz] at hd

theorem no_formal_hit {T n : Nat} (ht : 1 ≤ T) (hc : ClearBefore T 1 n)
    {i : Nat} (hi : i < n) (r : Nat) : ¬ Raw T 1 i r := by
  intro h
  obtain ⟨a,ha,ha',hsmall⟩ := raw_forces_small ht ht h
  have := hc a ha (by omega)
  omega

end RumorH1.Excursion
