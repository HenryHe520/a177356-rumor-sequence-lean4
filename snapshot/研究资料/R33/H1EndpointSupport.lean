import H1Cells

namespace RumorH1.EndpointSupport
open RumorH1 RumorH1.Four RumorH1.Fold RumorH1.FirstHit
  RumorH1.PrefixCount RumorH1.MirrorCohort

/-- This test does not specify or solve for an initial residue. -/
def Slot (t h r : Nat) : Prop :=
  ∃ w : List Nat, Binary w ∧ w.length = h ∧ (weight t w+r) % 2^h = 0

def turn (m d : Nat) := min (2*d) (m+3-2*d)

def pool (t : Nat) : Nat → List Nat
  | 0 => List.range' 1 ((t+2)/2)
  | h+1 => dedup ((pool t h).map (turn (t+h)))

theorem slot_rep (t h r : Nat) : Slot t h r ↔ ∃ x, Rep t x h r := by
  constructor
  · rintro ⟨w,hb,hl,hw⟩
    obtain ⟨x,hx⟩ := Nat.dvd_iff_mod_eq_zero.mpr hw
    exact ⟨x,w,hb,hl,hx.symm⟩
  · rintro ⟨x,w,hb,hl,hw⟩
    exact ⟨w,hb,hl,Nat.dvd_iff_mod_eq_zero.mp ⟨x,hw.symm⟩⟩

theorem slot_step (t h r : Nat) : Slot t (h+1) r ↔
    ∃ v, Slot t h v ∧ (2*v=r ∨ 2*v=t+h+1+r) := by
  rw [slot_rep]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv,he⟩ := rep_step.mp hx
    exact ⟨v,(slot_rep ..).mpr ⟨x,hv⟩,he⟩
  · rintro ⟨v,hv,he⟩
    obtain ⟨x,hx⟩ := (slot_rep ..).mp hv
    exact ⟨x,rep_step.mpr ⟨_,hx,he⟩⟩

theorem pool_bounds {t h d} (hd : d ∈ pool t h) : 1 ≤ d ∧ 2*d ≤ t+h+2 := by
  induction h generalizing d with
  | zero =>
    rw [pool,List.mem_range'] at hd
    obtain ⟨i,hi,he⟩ := hd
    omega
  | succ h ih =>
    rw [pool,mem_dedup,List.mem_map] at hd
    obtain ⟨e,he,rfl⟩ := hd
    have := ih he
    unfold turn; omega

theorem slot_pool {t h r} (hp : 1 ≤ r) (hr : r ≤ t+h+1) :
    Slot t h r ↔ low (t+h) r ∈ pool t h := by
  induction h generalizing r with
  | zero =>
    rw [slot_rep,pool,List.mem_range']
    unfold low
    constructor
    · intro _
      exact ⟨min r (t+0+2-r)-1,by omega,by omega⟩
    · intro _; exact ⟨r,rep_zero.mpr rfl⟩
  | succ h ih =>
    rw [slot_step,pool,mem_dedup,List.mem_map]
    constructor
    · rintro ⟨v,hv,he⟩
      refine ⟨_,(ih (by omega : 1 ≤ v) (by omega)).mp hv,?_⟩
      unfold low turn
      omega
    · rintro ⟨d,hd,he⟩
      have := pool_bounds hd
      have h1 : Slot t h d := by
        apply (ih (by omega) (by omega)).mpr
        rwa [show low (t+h) d=d by unfold low; omega]
      have h2 : Slot t h (t+h+2-d) := by
        apply (ih (by omega) (by omega)).mpr
        rwa [show low (t+h) (t+h+2-d)=d by unfold low; omega]
      unfold low turn at he
      by_cases hx : 2*d=r ∨ 2*d=t+h+1+r
      · exact ⟨d,h1,hx⟩
      · exact ⟨_,h2,by omega⟩

theorem slot_reflect {t h r} (hp : 1 ≤ r) (hr : r ≤ t+h+1) :
    Slot t h r ↔ Slot t h (t+h+2-r) := by
  rw [slot_pool hp hr,slot_pool (by omega) (by omega),
    show low (t+h) (t+h+2-r) = low (t+h) r by unfold low; omega]

theorem pair_test {t h} (ht : 4 ≤ t) (ho : (t+h)%2=1) :
    Slot t (h+1) 2 ↔ Slot t h 1 ∨ Slot t h ((t+h+1)/2) := by
  rw [slot_step]
  have he := slot_reflect (t:=t) (h:=h) (r:=(t+h+1)/2) (by omega) (by omega)
  constructor
  · rintro ⟨v,hv,hv'⟩
    rcases hv' with h1|h2
    · left; rwa [show 1=v by omega]
    · right; apply he.mpr; rwa [show t+h+2-(t+h+1)/2=v by omega]
  · rintro (hs|hs)
    · exact ⟨1,hs,.inl rfl⟩
    · exact ⟨_,he.mp hs,.inr (by omega)⟩

theorem actual_slot {t x h} (hx : 1 ≤ x) (hu : x ≤ t) (hp : run t x h ≠ 0) :
    Slot t h (run t x h) := by
  rw [(top_or_zero hx hu h).resolve_right hp]
  exact (slot_rep ..).mpr ⟨x,top_rep hx hu h⟩

end RumorH1.EndpointSupport
