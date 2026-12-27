import H1RecordChain

namespace RumorH1.RecordGain
open RumorH1 RumorH1.KernelSplit RumorH1.Adjacent RumorH1.RecordChain RumorH1.Lex
  RumorH1.SparseLex RumorH1.UnitChain RumorH1.Columns RumorH1.Dyadic RumorH1.Bits
  RumorH1.Four RumorH1.ExitSieve RumorH1.Observe

/-- A positive high coefficient lets one improve every word ending before the cut.
The last greedy 1 at the unit layer is replaced by 0. -/
theorem beat_prefix {t x i k} (hx : x ≤ t) (hu : run t x (i+1) = 1)
    (hm : 0 < K0 (t+(i+1)) k) :
    ∃ v, Exact t x v ∧ v.length = i+1+k ∧
      ∀ w, Exact t x w → w.length ≤ i → Improves w v := by
  obtain ⟨u,hu',hl⟩ := exact_at.mp hm
  have he : 2*run t x i=t+i+2 := by
    have hb := run_le_layer hx i
    rw [run] at hu
    by_cases ht : 2*run t x i < t+i+1
    · rw [Nat.mod_eq_of_lt ht] at hu; omega
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hu; omega
  have hv : Exact (t+i) (run t x i) (0::u) := by
    apply exact_cons.mpr
    refine ⟨by decide,by simp,?_⟩
    simp only [wnext,Nat.zero_mul,Nat.sub_zero,he]
    rw [show t+i+1=t+(i+1) by omega,show t+i+2=t+(i+1)+1 by omega]
    exact hu'
  refine ⟨_,prepend hx hv,?_,?_⟩
  · rw [List.length_append,bits_length,List.length_cons,hl]; omega
  intro w hw hi
  apply improve hx hw hi _ hv
  intro hz
  have := zero_at_of_dies_of_le (d := i+1) hz (by omega)
  omega

/-- Exact scaling for any finite string of K1 edges, independent of survival. -/
theorem scale {s : Nat → Nat} {n} (hp : 1 ≤ s 0)
    (hed : ∀ j, j ≤ n → Edge (s j) (s (j+1))) (k : Nat) :
    Low (s 0) (s (n+1)-s 0+k) = Low (s 0) (s (n+1)-s 0) +
      2^n * (Low (s (n+1)) k + K0 (s (n+1)) k) := by
  induction n generalizing k with
  | zero =>
    rw [shift_low hp (hed 0 (by omega)),Nat.pow_zero,Nat.one_mul,Nat.add_assoc]
  | succ n ih =>
    have haux : ∀ j, j ≤ n+1 → s 0 ≤ s j := by
      intro j hj
      induction j with
      | zero => exact Nat.le_refl _
      | succ j ij =>
        have := (hed j (by omega)).1
        have := ij (by omega)
        omega
    have he := hed (n+1) (by omega)
    have hv := he.1
    have hu := haux (n+1) (by omega)
    have he' : ∀ j, j ≤ n → Edge (s j) (s (j+1)) := fun j hj => hed j (by omega)
    let d := s (n+1+1)-s (n+1)
    have hsum : s (n+1+1)-s 0 = s (n+1)-s 0+d := by unfold d; omega
    rw [hsum,Nat.add_assoc,ih he' (d+k),ih he' d]
    unfold d
    rw [shift_low (by omega) he,shift_high (by omega) he,Nat.pow_succ]
    simp only [Nat.mul_add,Nat.mul_assoc,Nat.two_mul]
    omega

theorem gain {s} (hc : Chain s) (n : Nat) :
    Low (s 0) (s (n+2)-s 0) = Low (s 0) (s (n+1)-s 0) +
      2^n * K0 (s (n+1)) (s (n+2)-s (n+1)) := by
  have hr := chain_rows hc
  have e := hr.2.1 (n+1)
  have hh : s (n+1) < s (n+2) := e.1
  have hl := (chain_run hc (n+1)).1
  have hp := hc.1.1
  have h := scale (s := s) (n := n) (by omega) (fun j _ => hr.2.1 j)
    (s (n+2)-s (n+1))
  rw [show s (n+1)-s 0+(s (n+2)-s (n+1))=s (n+2)-s 0 by omega,
    (edge_link (by omega) e).mp (hc.2 (n+1)),Nat.zero_add] at h
  exact h

/-- The two conclusions concern the same segment of a hypothetical infinite orbit. -/
theorem mark_gain {s} (hc : Chain s) {n} (hm : Mark s (n+1)) :
    Low (s 0) (s (n+1)-s 0) + 2^n ≤ Low (s 0) (s (n+2)-s 0) ∧
    ∃ v, Exact (s 0) 1 v ∧ v.length = s (n+2)-s 0 ∧
      ∀ w, Exact (s 0) 1 w → w.length < s (n+1)-s 0 → Improves w v := by
  constructor
  · rw [gain hc n]
    have hb : 1 ≤ K0 (s (n+1)) (s (n+2)-s (n+1)) := hm
    have hh := Nat.mul_le_mul_left (2^n) hb
    rw [Nat.mul_one] at hh
    omega
  have hp := hc.1.1
  obtain ⟨h1,_,hr⟩ := chain_run hc (n+1)
  have h2 : s (n+1)+4 ≤ s (n+2) := (link_spec (chain_run hc (n+1)).2.1.1 (hc.2 (n+1))).1
  let i := s (n+1)-s 0-1
  have hi : i+1=s (n+1)-s 0 := by unfold i; omega
  rw [← hi] at hr
  have hu : s 0+(i+1)=s (n+1) := by omega
  have hk : 0 < K0 (s 0+(i+1)) (s (n+2)-s (n+1)) := by rw [hu]; exact hm
  obtain ⟨v,hv,hl,hb⟩ := beat_prefix (by omega : 1 ≤ s 0) hr hk
  exact ⟨v,hv,by omega,fun w hw hw' => hb w hw (by omega)⟩

private theorem first_positive {u d} (h : 0 < K0 u d) :
    ∃ k, 1 ≤ k ∧ k ≤ d ∧ 0 < K0 u k ∧ K0 u (k-1) = 0 := by
  induction d with
  | zero => simp [K0,col_nil] at h
  | succ d ih =>
    by_cases hp : 0 < K0 u d
    · obtain ⟨k,hk,hkd,hh,h0⟩ := ih hp
      exact ⟨k,hk,by omega,hh,h0⟩
    · exact ⟨d+1,by omega,by omega,h,by rw [Nat.add_sub_cancel]; omega⟩

/-- The gain can be concentrated at a single horizon. Equal prior counts exclude
any new unpadded words between l and h-1. -/
def Burst (u : Nat) : Prop :=
  ∀ b, ∃ l h v, b < l ∧ l < h ∧ Low u (h-1) = Low u l ∧
    Low u (h-1) + 2^b ≤ Low u h ∧ Exact u 1 v ∧ v.length=h ∧
    ∀ w, Exact u 1 w → w.length < l → Improves w v

theorem burst_of_chain {s} (hc : Chain s) (ha : Everywhere HasWord) :
    Burst (s 0) := by
  intro b
  obtain ⟨j,hj,hm⟩ := often_of_words hc ha b
  cases j with
  | zero => omega
  | succ n =>
    let u := s (n+1)
    let d := s (n+2)-u
    let l := u-s 0
    have hp := hc.1.1
    obtain ⟨h1,hu,hr⟩ := chain_run hc (n+1)
    have hl : b < l := by unfold l u; omega
    have hpos : 1 ≤ u := by unfold u; have := hu.1; omega
    have e : Edge u (s (n+2)) := (chain_rows hc).2.1 (n+1)
    have hz : Low u d = 0 := (edge_link hpos e).mp (hc.2 (n+1))
    obtain ⟨k,hk,hd,hh,hh0⟩ := first_positive (u := u) (d := d) hm
    have step : ∀ r, r ≤ d → Low (s 0) (l+r) =
        Low (s 0) l + 2^n * K0 u r := by
      intro r hrd
      have hw : Low u r ≤ Low u d := monotone_le _ _ hrd
      have hs := scale (s := s) (n := n) (by omega)
        (fun j _ => (chain_rows hc).2.1 j) r
      change Low (s 0) (l+r) = Low (s 0) l + 2^n * (Low u r + K0 u r) at hs
      rw [show Low u r=0 by omega,Nat.zero_add] at hs
      exact hs
    have hprev : Low (s 0) (l+k-1) = Low (s 0) l := by
      rw [show l+k-1=l+(k-1) by omega,step _ (by omega),hh0,Nat.mul_zero,Nat.add_zero]
    let i := l-1
    have hi : i+1=l := by unfold i; omega
    have hcut : s 0+(i+1)=u := by rw [hi]; unfold l u; omega
    have hr' : run (s 0) 1 (i+1) = 1 := by rw [hi]; exact hr
    have hm' : 0 < K0 (s 0+(i+1)) k := by rw [hcut]; exact hh
    obtain ⟨v,hv,hlen,hbeat⟩ := beat_prefix (by omega : 1 ≤ s 0) hr' hm'
    refine ⟨l,l+k,v,hl,by omega,hprev,?_,hv,by omega,fun w hw hw' => hbeat w hw (by omega)⟩
    rw [hprev, step _ hd]
    have hmul := Nat.mul_le_mul_left (2^n) (show 1 ≤ K0 u k from hh)
    rw [Nat.mul_one] at hmul
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show b ≤ n by omega)
    omega

theorem burst_no_best {u} (hb : Burst u) : ¬ HasBest u 1 := by
  rintro ⟨w,hw⟩
  obtain ⟨l,h,v,hl,_,_,_,hv,_,hb'⟩ := hb w.length
  exact hw.2 v hv (hb' w hw.1 hl)

theorem all_iff_no_burst {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasWord ∧ ∀ u, Eligible u → ¬ Burst u := by
  constructor
  · intro ha
    refine ⟨((all_iff_often hs).mp ha).1,?_⟩
    intro u hu hb
    have ht : 1 ≤ u := by have := hu.1; omega
    obtain ⟨k,hk⟩ := ha u 1 (by decide) ht
    exact burst_no_best hb ⟨_,greedy_best ht hk⟩
  · rintro ⟨ho,hn⟩
    apply (all_iff_often hs).mpr
    refine ⟨ho,?_⟩
    rintro ⟨s,hr,_⟩
    have h16 : 16 ≤ s 1 := by
      have h := hr.1.1
      have h' : s 0 < s 1 := (hr.2.1 0).1
      omega
    have hpos : ∀ i, 1 ≤ s i := by
      intro i
      induction i with
      | zero => have := hr.1.1; omega
      | succ i ih => have := (hr.2.1 i).1; omega
    have hs' : ∀ i, Link (s (i+1)) (s (i+2)) := fun i =>
      (adjacent_test (hpos i) (hr.2.1 i) (hr.2.1 (i+1))).mp (hr.2.2 i)
    have hc : Chain (fun i => s (i+2)) :=
      ⟨(link_spec h16 (hs' 0)).2.2.1,fun i => hs' (i+1)⟩
    exact hn _ hc.1 (burst_of_chain hc ((onK_word_iff hs).mp ho))

end RumorH1.RecordGain
