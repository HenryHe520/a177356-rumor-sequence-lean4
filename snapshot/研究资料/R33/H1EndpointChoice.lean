import H1EndpointFork

namespace RumorH1.EndpointChoice
open RumorH1 RumorH1.Dyadic RumorH1.Fold RumorH1.EndpointSupport
  RumorH1.EndpointFork RumorH1.Columns

/-- For a fixed terminal layer, removing one early digit preserves feasibility. -/
theorem shorten {t h r} (hs : Slot t (h+1) r) : Slot (t+1) h r := by
  induction h generalizing r with
  | zero =>
    exact (slot_rep ..).mpr ⟨r,rep_zero.mpr rfl⟩
  | succ h ih =>
    obtain ⟨x,hx,he⟩ := (slot_step ..).mp hs
    exact (slot_step ..).mpr ⟨x,ih hx,by omega⟩

theorem suffix {t h r} (hs : Slot t h r) (j : Nat) (hj : j ≤ h) :
    Slot (t+j) (h-j) r := by
  induction j with
  | zero => simpa using hs
  | succ j ih =>
    have hh := ih (by omega)
    rw [show h-j=h-(j+1)+1 by omega] at hh
    rw [← Nat.add_assoc]; exact shorten hh

theorem arrived {t x h} (_ht : 4 ≤ t) (hx : x ≤ t)
    (ha : run t x (h+1)=2) :
    run t x h=1 ∨ 2*run t x h=t+h+3 := by
  have hb := run_le_layer hx h
  rw [run] at ha
  by_cases hk : 2*run t x h < t+h+1
  · rw [Nat.mod_eq_of_lt hk] at ha; omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at ha; omega

theorem readings {t x h} (ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (ha : run t x (h+1)=2) :
    (run t x h=1 ∧ Slot t h 1) ∨
    (2*run t x h=t+h+3 ∧ Slot t h ((t+h+1)/2)) := by
  have hd := arrived ht hx ha
  have he := actual_slot hp hx (by omega : run t x h ≠ 0)
  rcases hd with hu|hm
  · exact .inl ⟨hu,by rwa [← hu]⟩
  · right
    refine ⟨hm,?_⟩
    have hs := (slot_reflect (by omega) (by omega)).mp he
    rwa [show (t+h+1)/2=t+h+2-run t x h by omega]

theorem choice {t x h} (ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (ho : (t+h)%2=1) (ha : run t x (h+1)=2) (hf : ¬ Fork t h) :
    (run t x h=1 ↔ Slot t h 1) ∧
    (2*run t x h=t+h+3 ↔ Slot t h ((t+h+1)/2)) := by
  have hd := readings ht hp hx ha
  unfold Fork at hf
  rcases hd with ⟨h1,h2⟩|⟨h1,h2⟩
  · have h3 : ¬ Slot t h ((t+h+1)/2) := fun h => hf ⟨ho,h2,h⟩
    exact ⟨iff_of_true h1 h2,iff_of_false (by omega) h3⟩
  · have h3 : ¬ Slot t h 1 := fun h => hf ⟨ho,h,h2⟩
    exact ⟨iff_of_false (by omega) h3,iff_of_true h1 h2⟩

theorem eventually_unique {t} (ht : 4 ≤ t) :
    ∃ N, ∀ h, N ≤ h → (t+h)%2=1 → ∀ x, 1 ≤ x → x ≤ t →
    run t x (h+1)=2 →
    (run t x h=1 ↔ Slot t h 1) ∧
    (2*run t x h=t+h+3 ↔ Slot t h ((t+h+1)/2)) := by
  obtain ⟨N,hn⟩ := finite_forks ht
  exact ⟨N,fun h hh ho x hp hx ha => choice ht hp hx ho ha (hn h hh)⟩

theorem two_column {t x h} (_ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (hl : run t x (h+1) ≠ 0) :
    0 < col t x (h+1) 2 ↔ run t x (h+1)=2 := by
  have hb : run t x (h+1) < t+h+1 := Nat.mod_lt _ (by omega)
  have he := (top_or_zero hp hx (h+1)).resolve_right hl
  rw [col_pos,positive_iff hp hx (by decide) (by omega)]
  constructor
  · rintro (hr|⟨_,hr⟩) <;> omega
  · intro h; exact .inl (by omega)

end RumorH1.EndpointChoice
