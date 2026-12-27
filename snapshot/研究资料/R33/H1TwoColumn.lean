import H1EndpointMass

namespace RumorH1.TwoColumn
open RumorH1 RumorH1.Columns RumorH1.Fold RumorH1.PrefixCount
  RumorH1.EndpointMass RumorH1.EndpointSupport

private theorem outside {t x} (ht : 1 ≤ t) (hx : t+2 ≤ x) (h : Nat) :
    col t x h 2 = 0 := by
  apply List.countP_eq_zero.mpr
  intro w hw
  obtain ⟨hb,hl⟩ := (mem_words h w).mp hw
  have hu := weight_max_bound t hb
  rw [hl,Nat.mul_comm (t+2)] at hu
  have hm := Nat.mul_le_mul_left (2^h) hx
  simp only [decide_eq_true_eq]
  omega

private theorem one_step {t x} (hn : 2*x ≠ t+2) (h : Nat) :
    col t x (h+1) 2 = col (t+1) (topStep (t+1) x) h 2 := by
  rw [col_head]
  unfold topStep
  by_cases hl : 2*x < t+1
  · rw [if_neg (by omega),if_pos (by omega),Nat.add_zero]
  by_cases he : 2*x=t+1
  · rw [if_pos (by omega),if_pos (by omega),Nat.sub_eq_zero_of_le (by omega),col_zero]
    simp
  rw [if_pos (by omega),if_neg (by omega),outside (by omega) (by omega : t+1+2 ≤ 2*x),Nat.zero_add]

private theorem child {t x y} (hp : 1 ≤ x) (hq : 1 ≤ y) (hs : x+y=t+2)
    (hn : 2*x ≠ t+2) :
    1 ≤ topStep (t+1) x ∧ 1 ≤ topStep (t+1) y ∧
    topStep (t+1) x + topStep (t+1) y = t+1+2 ∧
    low (t+1) (topStep (t+1) x) = path t x 1 ∧ path t x 1 ≠ 1 := by
  rw [path_step,path,tent]
  unfold topStep low turn
  split <;> split <;> omega

private theorem shift {t x y} (he : low (t+1) y = path t x 1) (h : Nat) :
    path t x (h+1) = path (t+1) y h ∧
    units t x (h+1) = units t x 1 + units (t+1) y h := by
  induction h with
  | zero => exact ⟨he.symm,by simp only [units,Nat.add_zero]⟩
  | succ h ih =>
    have hs : path t x (h+1+1)=path (t+1) y (h+1) := by
      rw [path_step,ih.1,path_step (t+1),show t+(h+1)=t+1+h by omega]
    refine ⟨hs,?_⟩
    rw [units,ih.2,hs,Nat.add_assoc]; rfl

private theorem part_step {t x y} (he : low (t+1) y = path t x 1) (h : Nat) :
    part t (h+1) 2 x = (if path t x 1=1 then 2 else 1)*part (t+1) h 2 y := by
  obtain ⟨hp,hu⟩ := shift he h
  unfold part
  rw [hp,hu,Nat.pow_add,show units t x 1 = (if path t x 1=1 then 1 else 0) by simp [units]]
  split <;> split <;> simp

theorem pair_column {t x y} (ht : 4 ≤ t) (hp : 1 ≤ x) (hq : 1 ≤ y) (hs : x+y=t+2)
    (h : Nat) : col t x h 2 + col t y h 2 = part t h 2 x := by
  induction h generalizing t x y with
  | zero =>
    rw [col_nil,col_nil,part,path,tent,units,Nat.pow_zero]
    unfold low
    split <;> split <;> split <;> omega
  | succ h ih =>
    by_cases he : 2*x=t+2
    · have h1 : path t x 1=1 := by
        rw [path_step,path,tent]; unfold low turn; omega
      have hh := part_step (x:=x) (t:=t) (y:=1) (by rw [h1]; unfold low; omega) h
      have hey : y=x := by omega
      rw [hey,col_head,if_pos (by omega),he,show t+2-(t+1)=1 by omega,
        hh,h1,if_pos rfl,← ih (by omega) (by decide) (by omega : 1 ≤ t+2)
          (by omega : 1+(t+2)=t+1+2)]
      omega
    · obtain ⟨hx,hy,hxy,hl,hn⟩ := child hp hq hs he
      rw [one_step he,one_step (by omega : 2*y ≠ t+2),ih (by omega) hx hy hxy,
          part_step hl,if_neg hn,Nat.one_mul]

theorem single_column {s} (hs : 4 ≤ s) (ho : s%2=1) (h : Nat) :
    col (s-1) ((s+1)/2) (h+1) 2 = part s h 2 1 := by
  rw [col_head,show s-1+1=s by omega,if_pos (by omega),
      show 2*((s+1)/2)=s+1 by omega,show s+1-s=1 by omega,Nat.add_comm]
  exact pair_column hs (by decide) (by omega) (by omega) h

end RumorH1.TwoColumn
