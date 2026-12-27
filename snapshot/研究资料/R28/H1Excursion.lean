import H1SparseLex

namespace RumorH1.Excursion
open RumorH1 RumorH1.Dyadic RumorH1.SmallHit RumorH1.LayerPack
  RumorH1.ExitSieve RumorH1.Observe RumorH1.Lex RumorH1.SparseLex

/-- Ignore the forced 2 in the first step. The next visit to {0,1,2} is 2. -/
def TwoFirst (u : Nat) : Prop :=
  ∃ d, 2 ≤ d ∧ run u 1 d = 2 ∧ ∀ i, 2 ≤ i → i < d → 3 ≤ run u 1 i

/-- The start of the history can be restricted to f(u), however slowly f grows. -/
def Probe (f : Nat → Nat) (u : Nat) : Prop :=
  LongUnit u ∧ (u%16 = 11 ∨ u%16 = 15) ∧ TwoFirst u ∧
    ∃ t x, t ≤ f u ∧ 2*t ≤ u ∧ x ≤ t ∧ run t x (u-t) = 1

def Grows (f : Nat → Nat) : Prop := ∀ t, ∃ b, ∀ u, b ≤ u → t ≤ f u

private theorem earliest {P : Nat → Prop} {n} (h : P n) :
    ∃ d, d ≤ n ∧ P d ∧ ∀ i, i < d → ¬ P i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,hp⟩ := hp
      obtain ⟨d,hd,hpd,hi⟩ := ih j hj hp
      exact ⟨d,by omega,hpd,hi⟩
    · exact ⟨n,by omega,h,fun i hi hpi => hp ⟨i,hi,hpi⟩⟩

/-- Extract an adjacent unit-to-mirror excursion from any mixed tail. -/
theorem probe_of_mixed {t x f} (hf : Grows f) (hx : x ≤ t) (hm : Mixed t x)
    (B : Nat) : ∃ u, B ≤ u ∧ Probe f u ∧ ¬ Dies u 1 := by
  obtain ⟨b,hb⟩ := hf t
  let c := b+B+t+16
  obtain ⟨a,j,ha,haj,hu,hj⟩ := hm c
  have he : run t x (j+1) = 2 := by
    rw [run,hj,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  have hn : ¬ Dies t x := mixed_live hm
  have hl : ∀ k, 1 ≤ run t x k := fun k => Nat.pos_of_ne_zero fun h => hn ⟨k,h⟩
  -- Take the last unit at or before j by minimizing its backward distance.
  obtain ⟨s,hs,⟨hsj,hsu⟩,hmin⟩ := earliest
    (P := fun s => s ≤ j ∧ run t x (j-s) = 1) (n := j-a)
    ⟨by omega,by rwa [show j-(j-a)=a by omega]⟩
  let i := j-s
  have hi : c < i := by unfold i; omega
  have hij : i < j := by
    change run t x i = 1 at hsu
    have hne : i ≠ j := by intro eq; rw [eq] at hsu; omega
    unfold i at *; omega
  have hiu : run t x i = 1 := hsu
  have hno : ∀ k, i < k → k ≤ j → run t x k ≠ 1 := by
    intro k hk hkj hk1
    apply hmin (j-k) (by unfold i at hk; omega)
    exact ⟨by omega, by rwa [show j-(j-k)=k by omega]⟩
  have transfer : ∀ d, run (t+i) 1 d = run t x (i+d) := by
    intro d
    rw [run_add,hiu]
  have htwo : TwoFirst (t+i) := by
    have he' : run (t+i) 1 (j+1-i) = 2 := by
      rw [transfer,show i+(j+1-i)=j+1 by omega,he]
    obtain ⟨d,hd,⟨hd2,hdv⟩,hdmin⟩ := earliest
      (P := fun d => 2 ≤ d ∧ run (t+i) 1 d = 2) (n := j+1-i) ⟨by omega,he'⟩
    refine ⟨d,hd2,hdv,?_⟩
    intro k hk hkd
    have hne : run (t+i) 1 k ≠ 2 := fun h => hdmin k hkd ⟨hk,h⟩
    rw [transfer] at hne ⊢
    have h1 := hno (i+k) (by omega) (by omega)
    have hpos := hl (i+k)
    omega
  unfold c at hi
  have hhist : run t x (t+i-t) = 1 := by rwa [Nat.add_sub_cancel_left]
  refine ⟨t+i,by omega,⟨⟨by omega,t,x,by omega,hx,hhist⟩,
    unit_layer_mod16 hx (by omega) hiu,htwo,t,x,hb _ (by omega),by omega,hx,hhist⟩,?_⟩
  rintro ⟨k,hk⟩
  exact hn ⟨i+k,(transfer k).symm.trans hk⟩

theorem allDie_iff_word_probe {S f} (hs : UnboundedDyadic S) (hf : Grows f) (B : Nat) :
    AllDie ↔ OnK S HasWord ∧ ∀ u, B ≤ u → Probe f u → Dies u 1 := by
  constructor
  · intro h
    refine ⟨restrict_K ?_,fun u _ hu => h u 1 (by decide) (by have := hu.1.1; omega)⟩
    intro t x hp hx
    obtain ⟨k,hk⟩ := h t x hp hx
    exact ⟨_,(greedy_best hx hk).1⟩
  · rintro ⟨ho,hu⟩ t x hp hx
    apply Classical.byContradiction
    intro hn
    obtain ⟨u,hB,hp',hn'⟩ := probe_of_mixed hf hx ((onK_iff_mixed hs).mp ho t x hp hx hn) B
    exact hn' (hu u hB hp')

end RumorH1.Excursion
