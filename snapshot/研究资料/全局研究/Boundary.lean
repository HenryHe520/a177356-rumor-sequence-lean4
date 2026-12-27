import Std

/- Even-layer boundary reduction. Uses Nat remainder with 0 absorbing.
   The initial value may equal the layer. -/
namespace Boundary

def next (m x : Nat) := (2*x)%(m+1)

def value (m x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => value (m+1) (next m x) k

def D (m x : Nat) := ∃ k, value m x k = 0
def Hit (c : Nat) := ∀ m x : Nat, 0 < x → x ≤ m → ∃ k, value m x k ≤ c
def H1 := ∀ m x : Nat, 0 < x → x ≤ m → D m x
def BE := ∀ m : Nat, 4 ≤ m → m%2 = 0 → D m m

theorem val_split (m x k j : Nat) :
    value m x (k+j) = value (m+k) (value m x k) j := by
  induction k generalizing m x with
  | zero => simp [value]
  | succ k ih =>
    rw [Nat.succ_add, value, value, ih, show m+1+k = m+k.succ by omega]

theorem next_lt (m x : Nat) : next m x < m+1 :=
  Nat.mod_lt _ (by omega)

theorem val_le {m x : Nat} (h : x ≤ m) (k : Nat) : value m x k ≤ m+k := by
  induction k generalizing m x with
  | zero => exact h
  | succ k ih =>
    rw [value, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (Nat.le_of_lt (next_lt m x))

theorem survives {m x : Nat} (h : ¬D m x) (k : Nat) :
    0 < value m x k ∧ ¬D (m+k) (value m x k) := by
  refine ⟨Nat.pos_of_ne_zero (fun h0 => h ⟨k,h0⟩), ?_⟩
  rintro ⟨j,hj⟩
  exact h ⟨k+j,by rw [val_split,hj]⟩

theorem dies_next {m x : Nat} (h : D m x) (hx : 0 < x) :
    D (m+1) (next m x) := by
  obtain ⟨_|k,hk⟩ := h
  · exact False.elim ((Nat.ne_of_gt hx) hk)
  · exact ⟨k,hk⟩

theorem next_form {m x : Nat} (hx : x ≤ m) :
    next m x = 2*x ∨ next m x + (m+1) = 2*x := by
  unfold next
  by_cases h : 2*x < m+1
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (show m+1 ≤ 2*x by omega),
        Nat.mod_eq_of_lt (show 2*x-(m+1)<m+1 by omega)]
    omega

theorem pair {m x y : Nat} (hm : 4 ≤ m) (hx : x ≤ m) (hy : y ≤ m)
    (hs : x+y = m+2) :
    (next m x = 0 ∧ next m y = 2 ∧ (m+1)%2 = 0) ∨
    (next m x = 1 ∧ next m y = 1 ∧ (m+1)%2 = 1) ∨
    (next m x = 2 ∧ next m y = 0 ∧ (m+1)%2 = 0) ∨
    (2 < next m x ∧ 2 < next m y ∧ next m x + next m y = m+3) := by
  have := next_form hx
  have := next_form hy
  have := next_lt m x
  have := next_lt m y
  omega

def Safe (m x : Nat) := 4 ≤ m ∧ 2 ≤ x ∧ x ≤ m ∧ ¬D m x ∧ D m (m+2-x)

theorem safe_next (b : BE) {m x : Nat} (h : Safe m x) :
    Safe (m+1) (next m x) := by
  obtain ⟨hm,hx,hl,ha,hd⟩ := h
  have dy := dies_next hd (by omega)
  have hq : 0 < next m x ∧ ¬D (m+1) (next m x) := survives ha 1
  have hr := next_lt m x
  rcases pair (y := m+2-x) hm hl (by omega) (by omega) with h0|h1|h2|hg
  · omega
  · have he : next m (m+2-x) = next m x := by omega
    rw [he] at dy
    exact False.elim (hq.2 dy)
  · refine ⟨by omega,by omega,by omega,hq.2,?_⟩
    rw [show m+1+2-next m x = m+1 by omega]
    exact b _ (by omega) h2.2.2
  · refine ⟨by omega,by omega,by omega,hq.2,?_⟩
    rw [show m+1+2-next m x = next m (m+2-x) by omega]
    exact dy

theorem safe_forever (b : BE) {m x : Nat} (h : Safe m x) (k : Nat) :
    Safe (m+k) (value m x k) := by
  induction k generalizing m x with
  | zero => exact h
  | succ k ih =>
    rw [value, ← Nat.add_assoc, Nat.add_right_comm]
    exact ih (safe_next b h)

theorem after_two (b : BE) {m : Nat} (hm : 4 ≤ m) (he : m%2 = 0)
    (ha : ¬D m 2) (k : Nat) : 2 ≤ value m 2 k := by
  have h : Safe m 2 := ⟨hm,by omega,by omega,ha,by simpa using b m hm he⟩
  exact (safe_forever b h k).2.1

theorem unit_after_hit {m x : Nat} (hx : x ≤ m) (hm : 3 ≤ m)
    (h : next m x = 1) : (m+1)%2 = 1 ∧ next (m+1) 1 = 2 := by
  have := next_form hx
  have hh : 2*1 < m+1+1 := by omega
  exact ⟨by omega, Nat.mod_eq_of_lt hh⟩

theorem reduction : H1 ↔ Hit 1 ∧ BE := by
  constructor
  · intro a
    refine ⟨?_,fun m hm _ => a m m (by omega) (by omega)⟩
    intro m x hx h
    obtain ⟨k,hk⟩ := a m x hx h
    exact ⟨k,by omega⟩
  · rintro ⟨small,b⟩ m x hx hl
    apply Classical.byContradiction
    intro ha
    obtain ⟨hp,hs⟩ := survives ha 4
    obtain ⟨k,hk⟩ := small _ _ hp (val_le hl 4)
    rw [← val_split] at hk
    let n := m+(3+k)
    let u := value m x (3+k)
    have hu : u ≤ n := val_le hl _
    have hn : 3 ≤ n := by unfold n; omega
    have hh : next n u = 1 := by
      have hf := (survives ha (4+k)).1
      have eq : value m x (4+k) = next n u := by
        rw [show 4+k = (3+k)+1 by omega,val_split]
        rfl
      omega
    obtain ⟨ho,h2⟩ := unit_after_hit hu hn hh
    have ht : ¬D (n+1+1) 2 := by
      have h' : ¬D n u := (survives ha (3+k)).2
      have h'' : ¬D (n+1) (next n u) := (survives h' 1).2
      rw [hh] at h''
      rw [← h2]
      exact (survives h'' 1).2
    obtain ⟨j,hj⟩ := small (n+1+1) 2 (by omega) (by omega)
    have hbad := after_two b (by omega) (by omega) ht j
    omega

end Boundary

#print axioms Boundary.val_split
#print axioms Boundary.next_lt
#print axioms Boundary.val_le
#print axioms Boundary.survives
#print axioms Boundary.dies_next
#print axioms Boundary.next_form
#print axioms Boundary.pair
#print axioms Boundary.safe_next
#print axioms Boundary.safe_forever
#print axioms Boundary.after_two
#print axioms Boundary.unit_after_hit
#print axioms Boundary.reduction
