import H1SparseRefresh
import H1MixedWindow

namespace RumorH1.Cells
open RumorH1 RumorH1.UnitChain RumorH1.SignedTail RumorH1.CarryBounds
  RumorH1.RecordChain RumorH1.MirrorCount RumorH1.Dyadic

/-- Cells H t v k e records k adjacent cells with e short actual lengths.
    Only a mirror endpoint can overlap the next cell by one step. -/
inductive Partition (H : Nat) : Nat → Nat → Nat → Nat → Prop where
  | stop (v) : Partition H v v 0 0
  | step {t h u v k e} (hh : 2 ≤ h)
      (he : (run t 1 h=1 ∧ u=t+h) ∨ (run t 1 h=2 ∧ u+1=t+h))
      (tail : Partition H u v k e) :
      Partition H t v (k+1) (e + if h ≤ H then 1 else 0)

private theorem first_mirror {t x d} (ht : 2 ≤ t) (hm : 0 < mirrors t x d) :
    ∃ k r, d=k+1+r ∧ 2*run t x k=t+k+3 ∧
      mirrors t x d = mirrors (t+k+1) 2 r + 1 := by
  induction d generalizing t x with
  | zero => simp [mirrors] at hm
  | succ d ih =>
    rw [mirrors] at hm ⊢
    split
    · rename_i h
      have he : 2*x%(t+1)=2 := by
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
      refine ⟨0,d,by omega,by simpa [run] using h,?_⟩
      rw [he,Nat.add_zero,Nat.add_comm]
    · rename_i h
      rw [if_neg h,Nat.zero_add] at hm
      obtain ⟨k,r,hd,hk,hr⟩ := ih (by omega) hm
      refine ⟨k+1,r,by omega,?_,?_⟩
      · rw [restart,show t+(k+1)=t+1+k by omega]; exact hk
      · rw [Nat.zero_add,hr,show t+(k+1)=t+1+k by omega]

theorem partition {t d} (ht : 16 ≤ t) (hr : run t 1 d=1) (hd : 1 ≤ d) (H : Nat) :
    ∃ e, Partition H t (t+d) (mirrors t 1 d+1) e := by
  induction d using Nat.strongRecOn generalizing t with
  | ind d ih =>
    have h1 : run t 1 1=2 := Nat.mod_eq_of_lt (by omega : 2*1<t+1)
    by_cases hm : mirrors t 1 d=0
    · have h2 : 2 ≤ d := by
        by_cases h : d=1
        · rw [h] at hr; omega
        omega
      rw [hm]
      exact ⟨_,.step h2 (.inl ⟨hr,rfl⟩) (.stop _)⟩
    obtain ⟨k,r,he,hk,hcount⟩ := first_mirror (by omega : 2 ≤ t) (by omega : 0 < mirrors t 1 d)
    have hk1 : 1 ≤ k := by
      by_cases h : k=0
      · rw [h,run] at hk; omega
      omega
    have he2 : run t 1 (k+1)=2 := by
      rw [run,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; omega
    have hu : 2*1%(t+k+1)=2 := Nat.mod_eq_of_lt (by omega : 2*1<t+k+1)
    have hs : run (t+k) 1 (r+1)=1 := by
      rw [restart,hu]
      rw [he,run_add,he2,← Nat.add_assoc] at hr
      exact hr
    obtain ⟨e,hp⟩ := ih (r+1) (by omega) (by omega) hs (by omega)
    rw [mirrors,if_neg (by omega : 2*1 ≠ t+k+3),Nat.zero_add,hu,
      show t+k+(r+1)=t+d by omega] at hp
    rw [hcount]
    exact ⟨_,.step (by omega : 2 ≤ k+1) (.inr ⟨he2,by omega⟩) hp⟩

theorem capacity {H t v k e} (hp : Partition H t v k e) :
    t+H*k ≤ v+H*e := by
  induction hp with
  | stop => simp
  | @step t h u v k e hh he tail ih =>
    rw [Nat.mul_succ,Nat.mul_add H e]
    split
    · rw [Nat.mul_one]; omega
    · rw [Nat.mul_zero]; omega

theorem real_excess {s} (hc : Chain s) (i H : Nat) (hH : 1 ≤ H) :
    ∃ e, Partition H (s i) (s (i+1)) (digit s i+1) e ∧
      digit s i ≤ e + ((s (i+1)-s i)/H-1) := by
  have ht := (chain_run hc i).2.1.1
  have h := link_spec ht (hc.2 i)
  obtain ⟨e,hp⟩ := partition ht h.2.2.2 (by omega) H
  rw [Nat.add_sub_cancel' (by omega : s i ≤ s (i+1)),← digit_mirrors hc] at hp
  refine ⟨e,hp,?_⟩
  have he := capacity hp
  have hl : digit s i + 1 - e ≤ (s (i+1)-s i)/H := by
    apply (Nat.le_div_iff_mul_le hH).mpr
    rw [Nat.mul_comm,Nat.mul_sub]
    omega
  omega

end RumorH1.Cells
