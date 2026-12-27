import H1EndpointSupport

namespace RumorH1.EndpointFork
open RumorH1 RumorH1.Fold RumorH1.EndpointSupport RumorH1.MirrorCohort

def Fork (t h : Nat) : Prop :=
  (t+h)%2=1 ∧ Slot t h 1 ∧ Slot t h ((t+h+1)/2)

open Classical in
noncomputable def forks (t : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => forks t h + if Fork t h then 1 else 0

theorem pool_live (t h : Nat) : 1 ≤ (pool t h).length := by
  induction h with
  | zero => rw [pool,List.length_range']; omega
  | succ h ih =>
    have hh : pool t h ≠ [] := by intro he; rw [he] at ih; simp at ih
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ hh
    have hm : turn (t+h) x ∈ pool t (h+1) := by
      rw [pool,mem_dedup]; exact List.mem_map_of_mem hx
    exact List.length_pos_of_mem hm

theorem pool_mono (t h : Nat) : (pool t (h+1)).length ≤ (pool t h).length := by
  rw [pool]
  let l := (pool t h).map (turn (t+h))
  have hsub : dedup l ⊆ l := fun {_} hx => (mem_dedup _ _).mp hx
  have := (dedup_nodup l).length_le_of_subset hsub
  simpa [l] using this

theorem merge_drop {t h a b} (ha : a ∈ pool t h) (hb : b ∈ pool t h)
    (hne : a ≠ b) (he : turn (t+h) a = turn (t+h) b) :
    (pool t (h+1)).length + 1 ≤ (pool t h).length := by
  rw [pool]
  let f := turn (t+h)
  let l := pool t h
  have hsub : dedup (l.map f) ⊆ (l.erase a).map f := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((mem_dedup _ _).mp hz)
    by_cases hxa : x=a
    · subst x; exact List.mem_map.mpr ⟨b,(List.mem_erase_of_ne (Ne.symm hne)).mpr hb,he.symm⟩
    · exact List.mem_map_of_mem ((List.mem_erase_of_ne hxa).mpr hx)
  have hd := (dedup_nodup _).length_le_of_subset hsub
  unfold f l at hd
  rw [List.length_map,List.length_erase_of_mem ha] at hd
  have := pool_live t h
  omega

theorem fork_drop {t h} (ht : 4 ≤ t) (hf : Fork t h) :
    (pool t (h+1)).length + 1 ≤ (pool t h).length := by
  obtain ⟨ho,hu,hm⟩ := hf
  have ha := (slot_pool (by decide) (by omega)).mp hu
  have hb := (slot_pool (by omega) (by omega)).mp hm
  apply merge_drop ha hb
  · unfold low; omega
  · unfold turn low; omega

theorem budget {t} (ht : 4 ≤ t) (h : Nat) :
    forks t h + (pool t h).length ≤ (t+2)/2 := by
  induction h with
  | zero => rw [forks,pool,List.length_range',Nat.zero_add]; exact Nat.le_refl _
  | succ h ih =>
    rw [forks]
    split
    · rename_i hf; have := fork_drop ht hf; omega
    · have := pool_mono t h; omega

theorem tail_budget {t} (ht : 4 ≤ t) (i n : Nat) :
    forks t (i+n) + 1 ≤ forks t i + (pool t i).length := by
  have aux : ∀ k, forks t (i+k)+(pool t (i+k)).length ≤ forks t i+(pool t i).length := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [← Nat.add_assoc,forks]
      split
      · rename_i hf; have := fork_drop ht hf; omega
      · have := pool_mono t (i+k); omega
  have := aux n
  have := pool_live t (i+n)
  omega

theorem finite_forks {t} (ht : 4 ≤ t) : ∃ k, ∀ h, k ≤ h → ¬ Fork t h := by
  apply Classical.byContradiction
  intro h
  have unb : ∀ k, ∃ i, k ≤ i ∧ Fork t i := by
    intro k
    apply Classical.byContradiction
    intro he
    exact h ⟨k,fun i hi hf => he ⟨i,hi,hf⟩⟩
  have mono : ∀ a b, a ≤ b → forks t a ≤ forks t b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [forks]; omega
  have many : ∀ k, ∃ i, k ≤ forks t i := by
    intro k
    induction k with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨i,hi⟩ := ih
      obtain ⟨j,hj,hf⟩ := unb i
      have := mono i j hj
      exact ⟨j+1,by rw [forks,if_pos hf]; omega⟩
  obtain ⟨i,hi⟩ := many (t+2)
  have := budget ht i
  omega

end RumorH1.EndpointFork
