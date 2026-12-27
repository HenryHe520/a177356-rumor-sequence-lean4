import H1Quarter
import H1Fold

/-! The binary lifting tree counts actual residues of the reversed sums.
Real orbit endpoints map into this finite set. -/
namespace RumorH1.Support
open RumorH1 RumorH1.Dyadic RumorH1.Missing RumorH1.WeightLoss
  RumorH1.Branch RumorH1.Potential RumorH1.Quarter

def allowed (S h : Nat) : List Nat :=
  (List.range (2^h)).filter (fun r => decide (0 < freq S [0] h r))

private theorem range_pair (f : Nat → Bool) (n : Nat) :
    ((List.range (2*n)).filter f).length =
      ((List.range n).filter (fun i => f (0+2*i))).length +
      ((List.range n).filter (fun i => f (1+2*i))).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*n.succ = (2*n).succ.succ by omega,List.range_succ,
      List.range_succ,List.range_succ]
    simp only [List.filter_append,List.length_append]
    rw [ih]
    simp only [List.filter_cons,List.filter_nil,Nat.zero_add,show 1+2*n = 2*n+1 by omega]
    cases f (2*n) <;> cases f (2*n+1) <;> simp <;> omega

theorem tree_card (S : Nat) (X : List Nat) (h : Nat) :
    tree live S X h =
    ((List.range (2^h)).filter (fun r => decide (0 < freq S X h r))).length := by
  induction h generalizing S X with
  | zero =>
    have hz : freq S X 0 0 = X.length := by simp [freq,weights,sums,mass_zero]
    rw [tree,Nat.pow_zero,show List.range 1 = [0] by decide]
    simp only [List.filter_cons,hz,decide_eq_true_eq,live]
    split <;> split <;> simp_all
  | succ h ih =>
    rw [tree,Nat.pow_succ,Nat.mul_comm (2^h),range_pair]
    simp only [freq_succ,ih]

theorem allowed_bound {S h B : Nat} (hs : h ≤ S) (hb : 1 ≤ B)
    (hh : 2^25*B*B*B*B ≤ h) :
    B * (allowed S h).length ≤ 2*2^h := by
  have he := support_quarter hs hb hh
  rw [tree_card] at he
  exact he

theorem mass_pos {X : List Nat} {i r : Nat} :
    0 < mass X i r ↔ ∃ x ∈ X, (x+r)%2^i = 0 := by
  induction X with
  | nil => simp [mass]
  | cons a X ih =>
    rw [mass]
    constructor
    · intro he
      by_cases h : (a+r)%2^i = 0
      · exact ⟨a,by simp,h⟩
      rw [if_neg h] at he
      obtain ⟨b,hb,hv⟩ := ih.mp (by omega)
      exact ⟨b,by simp [hb],hv⟩
    · rintro ⟨b,hb,hv⟩
      rcases List.mem_cons.mp hb with h|h
      · subst b; rw [if_pos hv]; omega
      · have := ih.mpr ⟨b,h,hv⟩
        omega

private theorem sum_embed (ws : List Nat) (X Y : List Nat) (c : Nat)
    (he : ∀ x ∈ X, c+2*x ∈ Y) :
    ∀ z ∈ sums X ws, c+2*z ∈ sums Y (ws.map (2*·)) := by
  induction ws generalizing X Y with
  | nil => exact he
  | cons w ws ih =>
    rw [List.map_cons,sums,sums]
    apply ih
    intro a ha
    unfold doubleList at *
    rcases List.mem_append.mp ha with h|h
    · exact List.mem_append.mpr (Or.inl (he _ h))
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,he _ hb,by omega⟩))

theorem orbit_sum {t y : Nat} (hy : y ≤ t) (h : Nat) :
    ∃ z ∈ sums [0] (weights (t+h) h), z + run t y h = 2^h*y := by
  induction h with
  | zero => exact ⟨0,by simp [weights,sums],by simp [run]⟩
  | succ h ih =>
    obtain ⟨z,hz,he⟩ := ih
    have hb := run_le_layer hy h
    let n := t+h+1
    have step : ∃ b ∈ doubleList [0] n, b + run t y (h+1) = 2*run t y h := by
      rw [run]
      by_cases hc : 2*run t y h < t+h+1
      · exact ⟨0,by simp [doubleList],by rw [Nat.mod_eq_of_lt hc,Nat.zero_add]⟩
      · refine ⟨n,by simp [doubleList],?_⟩
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        unfold n; omega
    obtain ⟨b,hb',hv⟩ := step
    rw [weights_succ,sums,show t+h.succ-1 = t+h by omega]
    refine ⟨b+2*z,sum_embed _ [0] _ b ?_ z hz,?_⟩
    · intro x hx
      have hh := List.mem_singleton.mp hx
      simpa [hh,n,Nat.add_assoc] using hb'
    · rw [Nat.pow_succ,Nat.mul_right_comm (2^h) 2]
      omega

theorem orbit_mem {t y : Nat} (hy : y ≤ t) (h : Nat) :
    run t y h % 2^h ∈ allowed (t+h) h := by
  obtain ⟨z,hz,he⟩ := orbit_sum hy h
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),decide_eq_true ?_⟩
  apply mass_pos.mpr
  exact ⟨z,hz,by rw [Nat.add_mod_mod,he,Nat.mul_mod_right]⟩

theorem late_mem {t y h S : Nat} (hy : y ≤ t) (hs : t+h ≤ S) :
    run t y (S-t) % 2^h ∈ allowed S h := by
  let j := S-t-h
  have he : S = t+j+h := by unfold j; omega
  have hv := orbit_mem (run_le_layer hy j) h
  rw [← run_add,← he,show j+h = S-t by omega] at hv
  exact hv

end RumorH1.Support
