import H1KernelSplit

namespace RumorH1.Adjacent
open RumorH1 RumorH1.Columns RumorH1.Fold RumorH1.Renewal RumorH1.ParityTest
  RumorH1.KernelSplit RumorH1.SmallHit RumorH1.UnitChain RumorH1.ExitSieve

def Edge (u v : Nat) : Prop := u < v ∧ K1 u (v-u) % 2 = 1
def MatchRows (u v w : Nat) : Prop :=
  K0 u (w-u) = K0 u (v-u) + K0 v (w-v)

theorem edge_first {u v} (hu : 1 ≤ u) (e : Edge u v) :
    First u 1 (v-u) ∧ First u (u+1) (v-u) := by
  obtain ⟨hlt,ho⟩ := e
  have hp := ho
  rw [k1_low hu (by omega)] at hp
  exact ⟨(first_odd hu (by decide) (by omega) (by omega)).mp hp,
    (first_odd hu (by omega) (by omega) (by omega)).mp ho⟩

theorem edge_unique {u v w} (hu : 1 ≤ u) (e : Edge u v) (e' : Edge u w) : v=w := by
  obtain ⟨hv,hv',h1⟩ := (edge_first hu e).1
  obtain ⟨hw,hw',h2⟩ := (edge_first hu e').1
  rcases Nat.lt_trichotomy (v-u) (w-u) with h|h|h
  · have := h2 _ hv h; omega
  · omega
  · have := h1 _ hw h; omega

theorem shift_high {u v} (hu : 1 ≤ u) (e : Edge u v) (k : Nat) :
    K0 u (v-u+k) = K0 u (v-u) + Low v k + K0 v k := by
  have hv := e.1
  have hs := (split_at_first hu (by omega) (by omega) (edge_first hu e).2 k).1
  rw [show u+(v-u)=v by omega] at hs
  exact hs

theorem shift_low {u v} (hu : 1 ≤ u) (e : Edge u v) (k : Nat) :
    Low u (v-u+k) = Low u (v-u) + Low v k + K0 v k := by
  have hv := e.1
  have hs := (split_at_first hu (by decide) (by omega) (edge_first hu e).1 k).1
  rw [show u+(v-u)=v by omega] at hs
  exact hs

theorem shift_unit {u v} (hu : 1 ≤ u) (e : Edge u v) {k} (hk : 1 ≤ k) :
    K1 u (v-u+k) = 2*K1 v k := by
  have hv := e.1
  have hs := (split_at_first hu (by omega) (by omega) (edge_first hu e).2 k).2
  rw [show u+(v-u)=v by omega,← k1_low (by omega) hk,← Nat.two_mul] at hs
  exact hs

theorem before_edge {u v k} (hu : 1 ≤ u) (e : Edge u v) (hk : k ≤ v-u) :
    Low u k = hits u 1 k := by
  have hf := (edge_first hu e).1
  have eq : bill u 1 k 0 = conv u k 0 (fun _ => 0) := by
    apply lower (by decide)
    intro i hi hik
    simp [unitBit,hf.2.2 i hi (by omega)]
  have hz : conv u k 0 (fun _ => 0) = 0 := by
    unfold conv
    induction List.range k with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,ih]; simp
  rw [Low,zero_column (by decide) hu,eq,hz,Nat.zero_add]

theorem edge_link {u v} (hu : 1 ≤ u) (e : Edge u v) :
    Link u v ↔ Low u (v-u) = 0 := by
  have hf := (edge_first hu e).1
  rw [before_edge hu e (Nat.le_refl _),hits_eq_zero (by decide) hu]
  constructor
  · rintro ⟨d,rfl,hm⟩
    have h := (first_small_iff_min_raw hu hu).mpr hm
    rw [Nat.add_sub_cancel_left,h.2.2.1]; decide
  · intro hn
    have ht := (unit_exact (by decide) hu).mp (col_pos.mp hf.2.1)
    have hr := top_or_zero (by decide) hu (v-u)
    have he : run u 1 (v-u) = 1 := by omega
    have huv := e.1
    refine ⟨v-u,by omega,(first_small_iff_min_raw hu hu).mp ⟨hf.1,by decide,he,?_⟩⟩
    intro j hj hjd
    have hne : run u 1 j ≠ 0 := fun hz => hn (zero_at_of_dies_of_le hz (by omega))
    have htop := (top_or_zero (by decide) hu j).resolve_right hne
    have h1 : top u 1 j ≠ 1 := by
      intro hh
      have hp := col_pos.mpr ((unit_exact (by decide) hu).mpr hh)
      have hz := hf.2.2 j hj hjd
      omega
    omega

theorem link_edge {u v} (hu : 1 ≤ u) (l : Link u v) : Edge u v := by
  obtain ⟨d,rfl,hm⟩ := l
  obtain ⟨hd,_,he,hc⟩ := (first_small_iff_min_raw hu hu).mpr hm
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel_left,k1_low hu hd,first_odd hu (by decide) (by omega) hd]
  refine ⟨hd,?_,?_⟩
  · rw [col_pos,unit_exact (by decide) hu]
    have := top_or_zero (by decide) hu d
    omega
  · intro j hj hjd
    have h := hc j hj hjd
    have ht := top_or_zero (by decide) hu j
    apply Classical.byContradiction; intro hn
    have hh := (unit_exact (by decide) hu).mp
      (col_pos.mp (Nat.pos_of_ne_zero hn : 0 < col u 1 j 1))
    omega

theorem adjacent_test {u v w} (hu : 1 ≤ u) (e : Edge u v) (f : Edge v w) :
    MatchRows u v w ↔ Link v w := by
  have hv := e.1
  have hw := f.1
  have h := shift_high hu e (w-v)
  rw [show v-u+(w-v)=w-u by omega] at h
  rw [edge_link (by omega) f]
  unfold MatchRows
  omega

theorem adjacent_parity {u v w} (hu : 1 ≤ u) (e : Edge u v) (f : Edge v w) :
    MatchRows u v w ↔ ∀ k, k ≤ w-v →
      K0 u (v-u+k) % 2 = (K0 u (v-u) + K0 v k) % 2 := by
  have hv := e.1
  rw [adjacent_test hu e f,edge_link (by omega) f,before_edge (by omega) f (Nat.le_refl _)]
  constructor
  · intro hz k hk
    have hne := (hits_eq_zero (by decide) (by omega : 1 ≤ v) _).mp hz
    have hk0 := (hits_eq_zero (by decide) (by omega : 1 ≤ v) k).mpr
      (fun h => hne (zero_at_of_dies_of_le h hk))
    rw [shift_high hu e,before_edge (by omega) f hk,hk0,Nat.add_zero]
  · intro h
    apply Classical.byContradiction; intro hn
    obtain ⟨k,hk,h1⟩ := first_one (Nat.pos_of_ne_zero hn)
    have heq := h k hk
    rw [shift_high hu e,before_edge (by omega) f hk,h1] at heq
    omega

end RumorH1.Adjacent
