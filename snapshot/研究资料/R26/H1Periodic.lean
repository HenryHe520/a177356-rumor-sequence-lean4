import H1Core

namespace RumorH1.Periodic
open RumorH1

def reach (n : Nat) (evenOnly : Bool) : Nat → Nat → Bool
  | 0, r => decide (r < n) && (!evenOnly || decide (r%2=0))
  | k+1, r =>
    decide (r < n+k+1) &&
      ((decide (r%2=0) && reach n evenOnly k (r/2)) ||
       (decide ((r+(n+k+1))%2=0) && reach n evenOnly k ((r+(n+k+1))/2)))

private theorem strict {n x : Nat} (hx : x < n) (k : Nat) :
    run n x k < n+k := by
  cases k with
  | zero => exact hx
  | succ k => exact Nat.mod_lt _ (by omega)

theorem reach_iff {n k r : Nat} {e : Bool} :
    reach n e k r = true ↔
      ∃ x, x < n ∧ (e = false ∨ x%2=0) ∧ run n x k = r := by
  induction k generalizing r with
  | zero => simp [reach,run]
  | succ k ih =>
    rw [reach]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨hr,⟨h, x,hx,hp,hv⟩|⟨h,x,hx,hp,hv⟩⟩
      · exact ⟨x,hx,hp,by rw [run,hv,Nat.mod_eq_of_lt (by omega)]; omega⟩
      · refine ⟨x,hx,hp,?_⟩
        rw [run,hv,show 2*((r+(n+k+1))/2)=r+(n+k+1) by omega]
        exact add_mod_eq_of_lt hr
    · rintro ⟨x,hx,hp,hv⟩
      have hh := strict hx k
      have ht := strict hx (k+1)
      refine ⟨by omega,?_⟩
      rw [run] at hv
      by_cases h : 2*run n x k < n+k+1
      · rw [Nat.mod_eq_of_lt h] at hv
        exact Or.inl ⟨by omega,x,hx,hp,by omega⟩
      · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hv
        exact Or.inr ⟨by omega,x,hx,hp,by omega⟩

def check (n k : Nat) :=
  (List.range (n+k)).all fun r => !reach n false k r || reach n true k r

theorem check_spec {n k : Nat} : check n k = true ↔
    ∀ r, r < n+k → reach n false k r = true → reach n true k r = true := by
  rw [check,List.all_eq_true]
  simp only [List.mem_range]
  apply forall_congr'
  intro r
  cases h : reach n false k r <;> simp

theorem check_iff {n k : Nat} (hn : n%2=0) (h4 : 4 ≤ n) (hk : 2 ≤ k) :
    check n k = true ↔ MLe n k := by
  rw [check_spec]
  constructor
  · intro H x hx
    rcases hx with ⟨hx,_⟩|he
    · have h := H _ (strict hx k) (reach_iff.mpr ⟨x,hx,Or.inl rfl,rfl⟩)
      obtain ⟨y,hy,hp,hv⟩ := reach_iff.mp h
      have hye : y%2=0 := by simpa using hp
      exact ⟨y,⟨hy,Or.inr (Or.inl hye)⟩,hv.symm⟩
    · subst x
      obtain ⟨h,h'⟩ := boundary_merge_two hn h4
      have ht := tail_eq _ _ _ _ h' (k-2)
      rw [show 2+(k-2)=k by omega] at ht
      exact ⟨_,⟨h,Or.inl rfl⟩,ht⟩
  · intro H r _ hr
    obtain ⟨x,hx,_,hv⟩ := reach_iff.mp hr
    obtain ⟨y,hy,he,hv'⟩ := ((Aset_eq_Eset_iff_MLe n k).mpr H r).mp ⟨x,by omega,hv⟩
    exact reach_iff.mpr ⟨y,hy,Or.inr he,hv'⟩

private theorem div_step {a b p : Nat} (h : a%(2*p) = b%(2*p)) :
    a/2%p = b/2%p := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, h]

private theorem par_step {a b p : Nat} (h : a%(2*p) = b%(2*p)) :
    a%2 = b%2 := by
  have hd : 2 ∣ 2*p := ⟨p,rfl⟩
  rw [← Nat.mod_mod_of_dvd a hd,← Nat.mod_mod_of_dvd b hd,h]

private theorem add_step {a b c d p : Nat} (h : a%p=b%p) (h' : c%p=d%p) :
    (a+c)%p=(b+d)%p := by rw [Nat.add_mod,h,h',← Nat.add_mod]

/-- The address of the endpoint includes its exact distance to the top
if the distance is small. -/
def Same (n m k r s : Nat) : Prop :=
  r%(2*2^k) = s%(2*2^k) ∧
  (r+m=s+n ∨ (r+2*2^k < n+k+2 ∧ s+2*2^k < m+k+2))

theorem reach_transport {n m k r s : Nat} (e : Bool)
    (hn : 2*2^k ≤ n+k) (hm : 2*2^k ≤ m+k)
    (hc : n%(2*2^k)=m%(2*2^k)) (hs : Same n m k r s) :
    reach n e k r = reach m e k s := by
  induction k generalizing r s with
  | zero =>
    unfold Same at hs
    simp only [Nat.pow_zero,Nat.mul_one] at hs
    have he : (r<n) = (s<m) := propext (by omega)
    simp only [reach,he,hs.1]
  | succ k ih =>
    unfold Same at hs
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2] at hn hm hc hs
    have hp := Nat.two_pow_pos k
    have ht : (r < n+k+1) = (s < m+k+1) := propext (by omega)
    rw [reach,reach]
    simp only [ht]
    by_cases h : s < m+k+1
    · have hn' : 2*2^k ≤ n+k := by omega
      have hm' : 2*2^k ≤ m+k := by omega
      have hc' : n%(2*2^k) = m%(2*2^k) := by
        have hd : 2*2^k ∣ 2*(2*2^k) := Nat.dvd_mul_left _ _
        rw [← Nat.mod_mod_of_dvd n hd,← Nat.mod_mod_of_dvd m hd,hc]
      have hh : (n+k+1)%(2*(2*2^k)) = (m+k+1)%(2*(2*2^k)) :=
        add_step (add_step hc rfl) rfl
      have hsum := add_step hs.1 hh
      have low := ih hn' hm' hc' (r := r/2) (s := s/2)
        ⟨div_step hs.1, Or.inr (by omega)⟩
      have high := ih hn' hm' hc' (r := (r+(n+k+1))/2) (s := (s+(m+k+1))/2)
        ⟨div_step hsum, by omega⟩
      simp only [low,high,par_step hs.1,par_step hsum]
    · simp [h]

private theorem cancel_mod {a b c p : Nat} (h : (a+c)%p = (b+c)%p) :
    a%p=b%p := by
  obtain ⟨i,j,hij⟩ := Nat.mod_eq_mod_iff.mp h
  exact Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩

private theorem representative {n m k r : Nat}
    (hm : 2*(2*2^k) ≤ m+k+2)
    (hc : n%(2*2^k)=m%(2*2^k)) (hr : r < n+k) :
    ∃ s, s < m+k ∧ Same n m k r s := by
  let B := 2*2^k
  have hp : B ≥ 2 := by unfold B; have := Nat.two_pow_pos k; omega
  by_cases h : r+B < n+k+2
  · have hlt := Nat.mod_lt r (show 0 < B by omega)
    change 2*B ≤ m+k+2 at hm
    refine ⟨r%B, by omega, ?_⟩
    unfold Same
    change r%B = (r%B)%B ∧ _
    rw [Nat.mod_mod]
    exact ⟨rfl, Or.inr ⟨h,by unfold B at *; omega⟩⟩
  · let s := r+m-n
    change 2*B ≤ m+k+2 at hm
    have he : s+n = r+m := by unfold s;omega
    refine ⟨s,by omega,?_,Or.inl he.symm⟩
    apply cancel_mod (c := n)
    rw [he]
    exact add_step rfl hc

theorem check_transfer {n m k : Nat}
    (hn : 2*2^k ≤ n+k) (hm : 2*(2*2^k) ≤ m+k+2)
    (hc : n%(2*2^k)=m%(2*2^k)) (h : check m k = true) :
    check n k = true := by
  rw [check_spec] at h ⊢
  intro r hr hv
  obtain ⟨s,hs,hp⟩ := representative hm hc hr
  have hm' : 2*2^k ≤ m+k := by have := Nat.two_pow_pos k; omega
  rw [reach_transport false hn hm' hc hp] at hv
  rw [reach_transport true hn hm' hc hp]
  exact h s hs hv

/-- Exact periodicity for genuine coverage, including the boundary seed n. -/
theorem periodic {n m k : Nat} (hen : n%2=0) (hem : m%2=0) (hn4 : 4 ≤ n)
    (hm4 : 4 ≤ m) (hk : 2 ≤ k) (hn : 2*(2*2^k) ≤ n+k+2)
    (hm : 2*(2*2^k) ≤ m+k+2) (hc : n%(2*2^k)=m%(2*2^k)) :
    MLe n k ↔ MLe m k := by
  rw [← check_iff hen hn4 hk,← check_iff hem hm4 hk]
  have := Nat.two_pow_pos k
  exact ⟨check_transfer (by omega) hn hc.symm,check_transfer (by omega) hm hc⟩

theorem family_20 {n : Nat} (hn : 28 ≤ n) (hc : n%32=20) : MLe n 4 := by
  apply (check_iff (by omega) (by omega) (by decide : 2 ≤ 4)).mp
  apply check_transfer (m := 84) (by simp;omega) (by decide) (by simpa using hc)
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem family_24 {n : Nat} (hn : 504 ≤ n) (hc : n%512=24) : MLe n 8 := by
  apply (check_iff (by omega) (by omega) (by decide : 2 ≤ 8)).mp
  apply check_transfer (m := 1048) (by simp;omega) (by decide) (by simpa using hc)
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem more8 {n : Nat} (hn : 504 ≤ n)
    (hc : n%512=184 ∨ n%512=312 ∨ n%512=376) : MLe n 8 := by
  apply (check_iff (by omega) (by omega) (by decide : 2 ≤ 8)).mp
  rcases hc with h|h|h
  · apply check_transfer (m := 1208) (by simp;omega) (by decide) (by simpa using h)
    decide +kernel
  · apply check_transfer (m := 1336) (by simp;omega) (by decide) (by simpa using h)
    decide +kernel
  · apply check_transfer (m := 1400) (by simp;omega) (by decide) (by simpa using h)
    decide +kernel

def exceptOne (n k g : Nat) :=
  (List.range (n+k)).all fun r =>
    !reach n false k r || reach n true k r || decide (r+g = n+k+2)

theorem except_spec {n k g : Nat} : exceptOne n k g = true ↔
    ∀ r, r < n+k → reach n false k r = true →
      reach n true k r = true ∨ r+g=n+k+2 := by
  rw [exceptOne,List.all_eq_true]
  simp only [List.mem_range]
  apply forall_congr'
  intro r
  cases h : reach n false k r <;> simp

theorem except_transfer {n m k g : Nat}
    (hn : 2*2^k ≤ n+k) (hm : 2*(2*2^k) ≤ m+k+2)
    (hc : n%(2*2^k)=m%(2*2^k)) (hg : g ≤ 2*2^k)
    (h : exceptOne m k g = true) : exceptOne n k g = true := by
  rw [except_spec] at h ⊢
  intro r hr hv
  obtain ⟨s,hs,hp⟩ := representative hm hc hr
  have hm' : 2*2^k ≤ m+k := by have := Nat.two_pow_pos k; omega
  rw [reach_transport false hn hm' hc hp] at hv
  rw [reach_transport true hn hm' hc hp]
  rcases h s hs hv with h1|h1
  · exact Or.inl h1
  · right; unfold Same at hp; omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem gate8 {n : Nat} (hn : 504 ≤ n)
    (hc : n%512=360 ∨ n%512=488) : exceptOne n 8 512 = true := by
  rcases hc with h|h
  · apply except_transfer (m := 1384) (by simp;omega) (by decide) (by simpa using h) (by decide)
    decide +kernel
  · apply except_transfer (m := 1512) (by simp;omega) (by decide) (by simpa using h) (by decide)
    decide +kernel

private def accept14 (u : Nat) : Bool := reach (32768+u) true 14 (u+16)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem test14 :
    (List.range 64).all (fun i => accept14 (512*i+360) && accept14 (512*i+488)) = true := by
  decide +kernel

theorem recover14 {n r : Nat} (hn : 32752 ≤ n)
    (hc : n%512=360 ∨ n%512=488) (he : r+32768 = n+16) :
    reach n true 14 r = true := by
  let u := n%32768
  have hu : u < 32768 := Nat.mod_lt _ (by decide)
  have hv : u%512=360 ∨ u%512=488 := by
    unfold u
    rw [Nat.mod_mod_of_dvd _ (by decide : 512 ∣ 32768)]
    exact hc
  have ht := List.all_eq_true.mp test14 (u/512) (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at ht
  have hw : accept14 u = true := by
    rcases hv with h|h
    · have e : 512*(u/512)+360 = u := by omega
      rw [e] at ht; exact ht.1
    · have e : 512*(u/512)+488 = u := by omega
      rw [e] at ht; exact ht.2
  have hc' : n%32768 = (32768+u)%32768 := by
    change u = _
    omega
  have hs : Same n (32768+u) 14 r (u+16) := by
    unfold Same
    change r%32768 = (u+16)%32768 ∧ _
    exact ⟨by omega, Or.inl (by omega)⟩
  rw [reach_transport true (by simp;omega) (by simp;omega) hc' hs]
  exact hw

theorem gap_step {n x k g : Nat}
    (hh : run n x k + g = n+k+2) (hg : 2 < g) (hl : 2*g ≤ n+(k+1)+2) :
    run n x (k+1) + 2*g = n+(k+1)+2 := by
  rw [run, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem gap14 {n x : Nat} (hn : 32752 ≤ n)
    (hh : run n x 8 + 512 = n+8+2) :
    run n x 14 + 32768 = n+16 := by
  have h9 := gap_step hh (by decide) (by omega)
  have h10 := gap_step h9 (by decide) (by omega)
  have h11 := gap_step h10 (by decide) (by omega)
  have h12 := gap_step h11 (by decide) (by omega)
  have h13 := gap_step h12 (by decide) (by omega)
  exact gap_step h13 (by decide) (by omega)

theorem family14 {n : Nat} (hn : 32752 ≤ n)
    (hc : n%512=360 ∨ n%512=488) : MLe n 14 := by
  apply (check_iff (by omega) (by omega) (by decide : 2 ≤ 14)).mp
  rw [check_spec]
  intro r _ hh
  obtain ⟨x,hx,_,hx'⟩ := reach_iff.mp hh
  subst r
  have h8 := (except_spec.mp (gate8 (by omega) hc)) (run n x 8) (strict hx 8)
    (reach_iff.mpr ⟨x,hx,Or.inl rfl,rfl⟩)
  rcases h8 with h|h
  · obtain ⟨y,hy,hye,hv⟩ := reach_iff.mp h
    exact reach_iff.mpr ⟨y,hy,hye,tail_eq n y x 8 hv 6⟩
  · exact recover14 hn hc (gap14 hn h)

end RumorH1.Periodic
#print axioms RumorH1.Periodic.family14
#print axioms RumorH1.Periodic.more8
#print axioms RumorH1.Periodic.check_transfer
#print axioms RumorH1.Periodic.except_transfer
#print axioms RumorH1.Periodic.recover14
#print axioms RumorH1.Periodic.family_24
#print axioms RumorH1.Periodic.periodic
#print axioms RumorH1.Periodic.family_20
