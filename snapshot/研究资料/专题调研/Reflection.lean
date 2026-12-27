import Std
namespace ReflectionSurvey

def orbit (t x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => 2*orbit t x k % (t+k+1)

def Hit : Prop := ∀ t x : Nat, 1 ≤ t → 1 ≤ x → x ≤ t → ∃ k, orbit t x k ≤ 2

def Break : Prop :=
  ∀ L : Nat, ∃ n, L ≤ n ∧ 4 ≤ n ∧ n%2=0 ∧
    ∀ z : Nat, 4 ≤ z → 2*z<n+2 → z%2=0 →
      ∃ k, orbit n z k + orbit n (n+2-z) k ≠ n+k+2

theorem after (t x k : Nat) : orbit t x (k+1) < t+k+1 := by
  rw [orbit]
  exact Nat.mod_lt _ (by omega)

theorem shift (t x i k : Nat) :
    orbit (t+i) (orbit t x i) k = orbit t x (i+k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [orbit,ih,← Nat.add_assoc i k 1,orbit, Nat.add_assoc t i k]

theorem step {m a b : Nat} (ha : a<m) (hb : b<m) (he : a+b=m+2) :
    (2*a%(m+1)+2*b%(m+1)≠m+3 ↔ 2*a%(m+1)≤2) := by
  have h : ∀ x : Nat, x<m → 2*x%(m+1) = if 2*x<m+1 then 2*x else 2*x-(m+1) := by
    intro x hx
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [h a ha,h b hb]
  split <;> split <;> omega

theorem preserve {n x : Nat} (hx : x<n) (h : ∀ k, 2 < orbit n x k) (k : Nat) :
    orbit n x k + orbit n (n+2-x) k = n+k+2 := by
  have b : ∀ y, y<n → ∀ i, orbit n y i < n+i := by
    intro y hy i
    cases i with
    | zero => exact hy
    | succ i => exact after n y i
  have hx0 : 2 < x := h 0
  induction k with
  | zero => simp only [orbit]; omega
  | succ k ih =>
    have e := step (b x hx k) (b (n+2-x) (by omega) k) ih
    have hs := h (k+1)
    rw [orbit] at hs
    rw [orbit,orbit]
    omega

theorem hit_iff_break : Hit ↔ Break := by
  constructor
  · intro hp L
    refine ⟨2*(L+2),by omega,by omega,by omega,?_⟩
    intro z hz hlo _
    obtain ⟨k,hk⟩ := hp (2*(L+2)) z (by omega) (by omega) (by omega)
    refine ⟨k,?_⟩
    cases k with
    | zero => rw [orbit] at hk; omega
    | succ k =>
      have := after (2*(L+2)) (2*(L+2)+2-z) k
      omega
  · intro hb t x _ _ _
    apply Classical.byContradiction
    intro hn
    have hs : ∀ k, 2 < orbit t x k := fun k => Nat.lt_of_not_ge (fun h => hn ⟨k,h⟩)
    obtain ⟨n,hl,_,he,br⟩ := hb (t+1)
    let j := n-(t+1)
    have hn' : t+j+1=n := by unfold j; omega
    let a := orbit t x (j+1)
    have hu : a<n := by have := after t x j; unfold a; omega
    have ha : a%2=0 := by
      unfold a
      rw [orbit,hn',Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero he)]
      omega
    have tail : ∀ k, 2 < orbit n a k := by
      intro k
      unfold a
      rw [show n=t+(j+1) by omega,shift]
      exact hs _
    have h0 : 2 < a := tail 0
    have hc : 2*a≠n+2 := by
      intro heq
      have := tail 1
      rw [orbit,orbit,heq,Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at this
      omega
    have eq := preserve hu tail
    by_cases h : 2*a<n+2
    · obtain ⟨k,hk⟩ := br a (by omega) h ha
      exact hk (eq k)
    · obtain ⟨k,hk⟩ := br (n+2-a) (by omega) (by omega) (by omega)
      rw [show n+2-(n+2-a)=a by omega,Nat.add_comm] at hk
      exact hk (eq k)

#print axioms hit_iff_break
end ReflectionSurvey
