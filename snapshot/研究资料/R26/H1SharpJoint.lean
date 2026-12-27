import H1Core

namespace RumorH1.Eight
open RumorH1

-- Digits are listed last step first.
def code (n x : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => decide (n+k+1 ≤ 2*run n x k) :: code n x k

def words (n : Nat) (even : Bool) : Nat → Nat → List (List Bool)
  | 0, r => if r < n ∧ decide (r%2=0) = even then [[]] else []
  | k+1, r =>
    if r < n+k+1 then
      (if r%2=0 then (words n even k (r/2)).map (false :: ·) else []) ++
      (if (r+(n+k+1))%2=0 then
        (words n even k ((r+(n+k+1))/2)).map (true :: ·) else [])
    else []

private theorem strict {n x : Nat} (hx : x < n) (k : Nat) :
    run n x k < n+k := by
  cases k with
  | zero => exact hx
  | succ k => exact Nat.mod_lt _ (by omega)

private theorem step {n k r : Nat} {e : Bool} {w : List Bool} :
    w ∈ words n e (k+1) r ↔ r < n+k+1 ∧
    ((r%2=0 ∧ ∃ t ∈ words n e k (r/2), false::t = w) ∨
    ((r+(n+k+1))%2=0 ∧ ∃ t ∈ words n e k ((r+(n+k+1))/2), true::t = w)) := by
  by_cases h : r < n+k+1
  · by_cases ha : r%2=0 <;> by_cases hb : (r+(n+k+1))%2=0 <;>
      simp [words,h,ha,hb]
  · simp [words,h]

theorem mem_iff {n k r : Nat} {e : Bool} {w : List Bool} :
    w ∈ words n e k r ↔
    ∃ x, x < n ∧ decide (x%2=0) = e ∧ run n x k = r ∧ code n x k = w := by
  induction k generalizing r w with
  | zero =>
    simp only [words,run,code]
    by_cases h : r < n ∧ decide (r%2=0) = e
    · rw [if_pos h, List.mem_singleton]
      constructor
      · intro he; exact ⟨r,h.1,h.2,rfl,he.symm⟩
      · rintro ⟨x,_,_,_,he⟩; exact he.symm
    · simp [if_neg h]; grind
  | succ k ih =>
    rw [step]
    constructor
    · rintro ⟨hr,⟨h,t,ht,rfl⟩|⟨h,t,ht,rfl⟩⟩
      · obtain ⟨x,hx,hp,hv,hc⟩ := ih.mp ht
        refine ⟨x,hx,hp,?_,?_⟩
        · rw [run,hv,Nat.mod_eq_of_lt (by omega)]; omega
        · rw [code,hc,decide_eq_false (by omega : ¬n+k+1 ≤ 2*run n x k)]
      · obtain ⟨x,hx,hp,hv,hc⟩ := ih.mp ht
        refine ⟨x,hx,hp,?_,?_⟩
        · rw [run,hv,show 2*((r+(n+k+1))/2)=r+(n+k+1) by omega]
          exact add_mod_eq_of_lt hr
        · rw [code,hc,decide_eq_true (by omega : n+k+1 ≤ 2*run n x k)]
    · rintro ⟨x,hx,hp,hv,rfl⟩
      have hh := strict hx k
      have ht := strict hx (k+1)
      refine ⟨by omega,?_⟩
      rw [run] at hv
      by_cases h : n+k+1 ≤ 2*run n x k
      · rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by omega)] at hv
        exact Or.inr ⟨by omega,code n x k,ih.mpr ⟨x,hx,hp,by omega,rfl⟩,by simp [code,h]⟩
      · rw [Nat.mod_eq_of_lt (by omega)] at hv
        exact Or.inl ⟨by omega,code n x k,ih.mpr ⟨x,hx,hp,by omega,rfl⟩,by simp [code,h]⟩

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

theorem words_transport {n m k r s : Nat} (e : Bool)
    (hn : 2*2^k ≤ n+k) (hm : 2*2^k ≤ m+k)
    (hc : n%(2*2^k)=m%(2*2^k)) (hs : Same n m k r s) :
    words n e k r = words m e k s := by
  induction k generalizing r s with
  | zero =>
    unfold Same at hs
    simp only [Nat.pow_zero,Nat.mul_one] at hs
    have he : (r<n) = (s<m) := propext (by omega)
    simp only [words,he,hs.1]
  | succ k ih =>
    unfold Same at hs
    rw [Nat.pow_succ,Nat.mul_comm (2^k) 2] at hn hm hc hs
    have hp := Nat.two_pow_pos k
    have ht : (r < n+k+1) = (s < m+k+1) := propext (by omega)
    simp only [words,ht]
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


def distance : List Bool → List Bool → Nat
  | [], t => t.length
  | v, [] => v.length
  | a::v,b::w => (if a=b then 0 else 1) + distance v w

def source := List.replicate 12 true ++ [false,false]

private theorem base_source : source ∈ words 33128 false 14 376 := by decide +kernel
private theorem base_even : (words 33128 true 14 376).length = 2 ∧
    (words 33128 true 14 376).all
    (fun w => decide (distance source w = 8 ∧ w.head? = some false)) = true := by
  decide +kernel

theorem sharp {n : Nat} (hn : 33128 ≤ n) (hc : n%32768=360) :
    ∃ x, x < n ∧ x%2 = 1 ∧ code n x 14 = source ∧
      run n x 14 = n-32752 ∧
      (∃ y, y < n ∧ y%2 = 0 ∧ run n x 14 = run n y 14) ∧
      ∀ y, y < n → y%2 = 0 → run n x 14 = run n y 14 →
        distance (code n x 14) (code n y 14) = 8 ∧
        ∀ j < 14, run n x j ≠ run n y j := by
  have hs : Same n 33128 14 (n-32752) 376 := by
    unfold Same
    change (n-32752)%32768=376%32768 ∧ _
    exact ⟨by omega,Or.inl (by omega)⟩
  have heq (e : Bool) : words n e 14 (n-32752) = words 33128 e 14 376 :=
    words_transport e (by simp;omega) (by decide) (by simpa using hc) hs
  have ht := base_source
  rw [← heq false] at ht
  obtain ⟨x,hx,hxo,hxt,hxw⟩ := mem_iff.mp ht
  have hodd : x%2=1 := by simp at hxo; omega
  refine ⟨x,hx,hodd,hxw,hxt,?_,?_⟩
  · have hl := base_even.1
    rw [← heq true] at hl
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _
      (show words n true 14 (n-32752) ≠ [] by intro h; simp [h] at hl)
    obtain ⟨y,hy,hy0,hyt,_⟩ := mem_iff.mp hw
    exact ⟨y,hy,by simpa using hy0,hxt.trans hyt.symm⟩
  · intro y hy hye hh
    have hw : code n y 14 ∈ words 33128 true 14 376 := by
      rw [← heq true]
      exact mem_iff.mpr ⟨y,hy,by simp [hye],hh.symm.trans hxt,rfl⟩
    have hw' := of_decide_eq_true (List.all_eq_true.mp base_even.2 _ hw)
    refine ⟨by rw [hxw]; exact hw'.1,?_⟩
    intro j hj he
    have hl := tail_eq n x y j he (13-j)
    rw [show j+(13-j)=13 by omega] at hl
    have h1 : (code n x (13+1)).head? = some true := by
      change (code n x 14).head? = some true
      rw [hxw]; rfl
    have h2 : (code n y (13+1)).head? = some false := hw'.2
    rw [code,hl] at h1
    rw [code] at h2
    simp only [List.head?_cons,Option.some.injEq] at h1 h2
    simp [h1] at h2

end RumorH1.Eight
#print axioms RumorH1.Eight.sharp
