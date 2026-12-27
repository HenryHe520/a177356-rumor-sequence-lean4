import H1Lex

namespace RumorH1.SparseLex
open RumorH1 RumorH1.Four RumorH1.Bits RumorH1.Dyadic RumorH1.FirstHit
  RumorH1.ExitSieve RumorH1.Observe RumorH1.Lex RumorH1.Fold

def OnK (S : Nat → Prop) (P : Nat → Nat → Prop) : Prop :=
  ∀ N r, Observe.Dyadic N → 2 ≤ N → S N → K N r → P (2*N) r

def Everywhere (P : Nat → Nat → Prop) : Prop :=
  ∀ t x, 1 ≤ x → x ≤ t → P t x

theorem restrict_K {P S} (h : Everywhere P) : OnK S P := by
  intro N r _ _ _ hK
  obtain ⟨hp,y,_,hy,rfl⟩ := hK
  have := run_le_layer hy N
  exact h _ _ hp (by omega)

/-- Observation at an arbitrarily late absolute layer along a surviving orbit. -/
theorem observe_late {P S} (hs : UnboundedDyadic S) (ho : OnK S P)
    {t x} (hx : x ≤ t) (hn : ¬ Dies t x) (b : Nat) :
    ∃ k, b ≤ k ∧ P (t+k) (run t x k) := by
  obtain ⟨N,hN,hd,hsN⟩ := hs (t+b+2)
  have he : t+(N-t) = N := by omega
  have hp : ∀ k, 0 < run t x k := fun k => Nat.pos_of_ne_zero fun h => hn ⟨k,h⟩
  have hy := run_le_layer hx (N-t)
  refine ⟨N-t+N, by omega, ?_⟩
  rw [run_add, he, show t+(N-t+N) = 2*N by omega]
  apply ho N _ hd (by omega) hsN
  have hr := hp (N-t+N)
  rw [run_add, he] at hr
  exact ⟨hr,_,hp (N-t),by omega,rfl⟩

theorem onK_word_iff {S} (hs : UnboundedDyadic S) :
    OnK S HasWord ↔ Everywhere HasWord := by
  refine ⟨?_, restrict_K⟩
  intro ho t x _ hx
  by_cases hd : Dies t x
  · obtain ⟨k,hk⟩ := hd
    exact ⟨_,(greedy_best hx hk).1⟩
  obtain ⟨k,_,w,hw⟩ := observe_late hs ho hx hd 0
  exact ⟨_,prepend hx hw⟩

theorem best_forces_zero (hall : Everywhere HasWord) {t x} (hx : x ≤ t)
    {w} (hw : Exact t x w) (hmax : ∀ v, Exact t x v → ¬ Improves w v) :
    run t x w.length = 0 := by
  by_cases hz : run t x w.length = 0
  · exact hz
  exact best_terminates hx ⟨hw,hmax⟩ (Nat.le_refl _)
    (hall _ _ (Nat.pos_of_ne_zero hz) (run_le_layer hx _))

theorem allDie_iff_onK_best {S} (hs : UnboundedDyadic S) :
    AllDie ↔ OnK S HasBest := by
  constructor
  · intro hall
    apply restrict_K
    intro t x hp hx
    obtain ⟨k,hk⟩ := hall t x hp hx
    exact ⟨_,greedy_best hx hk⟩
  · intro ho t x _ hx
    have hall := (onK_word_iff hs).mp (fun N r hd hN hS hK => by
      obtain ⟨w,hw⟩ := ho N r hd hN hS hK
      exact ⟨w,hw.1⟩)
    apply Classical.byContradiction
    intro hn
    obtain ⟨k,_,w,hw⟩ := observe_late hs ho hx hn 0
    have hz := best_forces_zero hall (run_le_layer hx k) hw.1 hw.2
    exact hn ⟨k+w.length,by rw [run_add]; exact hz⟩

theorem exact_has_primitive {t x} (hp : 1 ≤ x) {w} (hw : Exact t x w) :
    ∃ k, k < w.length ∧ Primitive t x (k+1) := by
  have aux : ∀ n, Rep t x n 0 → ∃ k, k < n ∧ Primitive t x (k+1) := by
    intro n
    induction n with
    | zero =>
      intro h
      have := rep_zero.mp h
      omega
    | succ n ih =>
      intro h
      obtain ⟨v,hv,he⟩ := rep_step.mp h
      rcases he with he|he
      · have : v = 0 := by omega
        subst v
        obtain ⟨k,hk,hp'⟩ := ih hv
        exact ⟨k,by omega,hp'⟩
      · exact ⟨n,by omega,primitive_step.mpr ⟨v,hv,by omega⟩⟩
  exact aux w.length ⟨w,hw.1,rfl,by simpa using hw.2⟩

theorem primitive_has_word {t x h} (hw : Primitive t x h) : HasWord t x := by
  obtain ⟨u,hu,rfl,he⟩ := hw
  refine ⟨u++[1],?_,by simpa using he⟩
  intro b hb
  rcases List.mem_append.mp hb with hb|hb
  · exact hu b hb
  · exact .inr (List.mem_singleton.mp hb)

/-- A unit hit strictly after the cut, then a mirror zero. -/
def Mixed (t x : Nat) : Prop :=
  ∀ B, ∃ i j, B < i ∧ i ≤ j ∧ run t x i = 1 ∧ 2*run t x j = t+j+3

theorem mixed_live {t x} (hm : Mixed t x) : ¬ Dies t x := by
  rintro ⟨k,hk⟩
  obtain ⟨i,_,hi,_,hu,_⟩ := hm k
  have hz := zero_at_of_dies_of_le hk (show k ≤ i by omega)
  omega

/-- Exact criterion at every cut, including cuts right on a unit. -/
theorem cut_iff {t x} (hx : x ≤ t) (hn : ¬ Dies t x) (b : Nat) :
    HasWord (t+b) (run t x b) ↔
      ∃ i j, b < i ∧ i ≤ j ∧ run t x i = 1 ∧ 2*run t x j = t+j+3 := by
  have hp : ∀ k, 1 ≤ run t x k := fun k => Nat.pos_of_ne_zero fun h => hn ⟨k,h⟩
  have hf := @false_primitive_iff (t+b) (run t x b)
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨k,_,hk⟩ := exact_has_primitive (hp b) hw
    have hz : run (t+b) (run t x b) (k+1) ≠ 0 := by
      rw [← run_add]; exact Nat.ne_of_gt (hp _)
    obtain ⟨⟨i,hi,hik,hu⟩,hm⟩ :=
      (hf (k := k) (hp b) (run_le_layer hx b)).mp ⟨hk,hz⟩
    refine ⟨b+i,b+k,by omega,by omega,by rw [run_add]; exact hu,?_⟩
    rw [run_add]; omega
  · rintro ⟨i,j,hi,hij,hu,hm⟩
    refine primitive_has_word ((hf (k := j-b) (hp b) (run_le_layer hx b)).mpr ?_).1
    refine ⟨⟨i-b,by omega,by omega,?_⟩,?_⟩
    · rwa [← run_add, show b+(i-b)=i by omega]
    · rw [← run_add, show b+(j-b)=j by omega]; omega

theorem onK_iff_mixed {S} (hs : UnboundedDyadic S) :
    OnK S HasWord ↔ Everywhere (fun t x => ¬ Dies t x → Mixed t x) := by
  rw [onK_word_iff hs]
  constructor
  · intro hall t x _ hx hn b
    exact (cut_iff hx hn b).mp
      (hall _ _ (Nat.pos_of_ne_zero fun hz => hn ⟨b,hz⟩) (run_le_layer hx b))
  · intro h t x hp hx
    by_cases hd : Dies t x
    · obtain ⟨k,hk⟩ := hd
      exact ⟨_,(greedy_best hx hk).1⟩
    exact (cut_iff hx hd 0).mpr (h t x hp hx hd 0)

end RumorH1.SparseLex
