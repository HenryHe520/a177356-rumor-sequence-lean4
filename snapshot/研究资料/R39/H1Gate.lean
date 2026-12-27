import H1Four

namespace PairDebt

/-- free means that an earlier reverse step has used the large branch.
The lower bound is then deliberately relaxed. -/
def gate : Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _ => true
  | h+1, m, g, free =>
    ((g%2==0) && (free || decide (6≤g)) && gate h (m-1) (g/2) free) ||
    (((m+g)%2==0) && gate h (m-1) ((m+g)/2) true)

theorem interior {t x : Nat} (hx : x<t) (k : Nat) : run t x k < t+k := by
  cases k with
  | zero => exact hx
  | succ k => rw [run,Nat.add_succ];exact Nat.mod_lt _ (by omega)

theorem gate_sound {t x : Nat} (hx : x<t) (h m g u v : Nat) (f : Bool)
    (hm : t+h=m+2^h*u) (ht : h≤m)
    (eg : run t x h + (g+2^h*v)=t+h+2)
    (hv : f=false → v=0) : gate h m g f=true := by
  induction h generalizing m g u v f with
  | zero => rfl
  | succ h ih =>
    have hy := interior hx h
    have e := division hy
    rw [run] at eg
    simp only [Nat.pow_succ,Nat.mul_right_comm (2^h) 2] at hm eg
    have he : t+h=(m-1)+2^h*(u*2) := by rw [← Nat.mul_assoc]; omega
    simp only [gate,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    rcases (show bit (t+h) (run t x h)=0 ∨ bit (t+h) (run t x h)=1 by omega) with hb|hb
    · rw [hb,Nat.mul_zero] at e
      right
      refine ⟨by omega,ih _ _ (u*2) (u+v) true he (by omega) ?_ (by simp)⟩
      rw [Nat.mul_add (2^h)]
      -- the extra multiple contributed by m also enters the new gap
      omega
    · rw [hb,Nat.mul_one] at e
      left
      have hl : f=true ∨ 6≤g := by
        cases f with
        | true => exact .inl rfl
        | false =>
          have := hv rfl
          subst v
          simp only [Nat.mul_zero] at eg
          omega
      exact ⟨⟨by omega,hl⟩,ih _ _ (u*2) v f he (by omega) (by omega) hv⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem gate17 (g : Nat) (e : g=8 ∨ g=512) :
    gate 19 34816 g false=false := by
  rcases e with rfl|rfl <;> decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem gate122 (g : Nat) (e : g=8 ∨ g=512 ∨ g=2048 ∨ g=4096) :
    gate 35 249856 g false=false := by
  rcases e with rfl|rfl|rfl|rfl <;> decide +kernel

theorem clean122 {t x q g : Nat} (hx : x<t) (ht : t+35=249856+34359738368*q)
    (eg : run t x 35+g=t+35+2) : ¬(g=8 ∨ g=512 ∨ g=2048 ∨ g=4096) := by
  intro e
  have h := gate_sound hx 35 249856 g q 0 false ht (by decide) (by simpa using eg) (by simp)
  rw [gate122 g e] at h
  contradiction

end PairDebt
