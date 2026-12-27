import H1LongFork

namespace RumorH1.EndpointMass
open RumorH1 RumorH1.MirrorCohort RumorH1.Fold RumorH1.EndpointSupport RumorH1.EndpointFork

def seeds (t : Nat) := List.range' 1 (t+1)

def path (t x h : Nat) := tent t (low t x) h

def units (t x : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => units t x h + if path t x (h+1)=1 then 1 else 0

def part (t h r x : Nat) := if path t x h=r then 2^units t x h else 0

def load (t h r : Nat) := ((seeds t).map (part t h r)).sum

theorem path_step (t x h : Nat) :
    path t x (h+1) = turn (t+h) (path t x h) := rfl

theorem path_in {t x} (hx : x ∈ seeds t) (h : Nat) :
    path t x h ∈ pool t h := by
  induction h with
  | zero =>
    rw [seeds,List.mem_range'] at hx
    obtain ⟨i,hi,he⟩ := hx
    rw [pool,List.mem_range']
    unfold path low
    rw [tent]
    exact ⟨min x (t+2-x)-1,by omega,by omega⟩
  | succ h ih =>
    rw [pool,mem_dedup,path_step]; exact List.mem_map_of_mem ih

theorem stable_size (t : Nat) :
    ∃ N, ∀ h, N ≤ h → (pool t (h+1)).length = (pool t h).length := by
  have aux : ∀ k n, (pool t n).length ≤ k →
      ∃ N, ∀ h, N ≤ h → (pool t (h+1)).length = (pool t h).length := by
    intro k
    induction k with
    | zero =>
      intro n hn
      have := pool_live t n
      omega
    | succ k ih =>
      intro n hn
      by_cases h : ∃ j, (pool t j).length ≤ k
      · obtain ⟨j,hj⟩ := h; exact ih j hj
      have up : ∀ j, n ≤ j → (pool t j).length ≤ k+1 := by
        intro j hj
        induction hj with
        | refl => exact hn
        | step _ hi => exact Nat.le_trans (pool_mono ..) hi
      refine ⟨n,fun j hj => ?_⟩
      have hl : k < (pool t (j+1)).length := Nat.lt_of_not_ge (fun hle => h ⟨j+1,hle⟩)
      have := up j hj
      have := pool_mono t j
      omega
  exact aux _ 0 (Nat.le_refl _)

private theorem mul_sum {L : List Nat} {f g : Nat → Nat} {b : Nat}
    (he : ∀ x ∈ L, f x = b*g x) : (L.map f).sum = b*(L.map g).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add,
        he a (by simp),ih (fun x hx => he x (by simp [hx]))]

theorem transfer {t x h} (hx : x ∈ seeds t)
    (he : (pool t (h+1)).length = (pool t h).length) :
    load t (h+1) (path t x (h+1)) =
       (if path t x (h+1)=1 then 2 else 1) * load t h (path t x h) := by
  apply mul_sum
  intro y hy
  have same : path t y (h+1)=path t x (h+1) ↔ path t y h=path t x h := by
    rw [path_step,path_step]
    constructor
    · intro ha
      apply Classical.byContradiction
      intro hn
      have := merge_drop (path_in hy h) (path_in hx h) hn ha
      omega
    · intro ha; rw [ha]
  unfold part
  by_cases ha : path t y h=path t x h
  · rw [if_pos (same.mpr ha),if_pos ha,units,same.mpr ha]
    split <;> simp [Nat.pow_succ,Nat.mul_comm]
  · rw [if_neg (fun h => ha (same.mp h)),if_neg ha,Nat.mul_zero]

theorem growth {t x N} (hx : x ∈ seeds t)
    (he : ∀ h, N ≤ h → (pool t (h+1)).length = (pool t h).length)
    {j} (hj : N ≤ j) :
    load t j (path t x j) =
      2^(units t x j - units t x N) * load t N (path t x N) := by
  have aux : ∀ h, N ≤ h → units t x N ≤ units t x h := by
    intro h hh
    induction hh with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [units]; omega
  induction hj with
  | refl => simp
  | @step h hh ih =>
    have := aux h hh
    rw [transfer hx (he h hh),ih,units]
    split
    · rw [show units t x h+1-units t x N=units t x h-units t x N+1 by omega,
          Nat.pow_succ,Nat.mul_comm (2^_) 2,Nat.mul_assoc]
    · simp

theorem living_path {t x h} (hp : 1 ≤ x) (hx : x ≤ t) (hl : run t x h ≠ 0) :
    path t x h = low (t+h) (run t x h) := by
  rw [(top_or_zero hp hx h).resolve_right hl,top_fold hp hx]
  rfl

end RumorH1.EndpointMass
