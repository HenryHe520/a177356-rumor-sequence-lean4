import H1Four

/-! Round 5. Real quotient bits, as opposed to an arbitrary WValid list.
The dyadic agreement bound is a separate task. -/
namespace RumorH1.Bits
open RumorH1.Four

def bit (t x : Nat) : Nat := if 2*x < t+1 then 0 else 1

def bits (t x : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => bit t x :: bits (t+1) (2*x % (t+1)) k

theorem step (t x : Nat) (hx : x ≤ t) :
    bit t x * (t+1) ≤ 2*x ∧
    wnext t x (bit t x) = 2*x % (t+1) := by
  unfold bit wnext
  split
  · rename_i h
    rw [Nat.mod_eq_of_lt h]
    simp
  · rw [Nat.mod_eq_sub_mod (by omega : t+1 ≤ 2*x),
        Nat.mod_eq_of_lt (by omega : 2*x-(t+1) < t+1)]
    simp only [Nat.one_mul, and_true]
    omega

theorem bridge (k : Nat) : ∀ t x, x ≤ t →
    (bits t x k).length = k ∧
    (∀ q ∈ bits t x k, q = 0 ∨ q = 1) ∧
    WValid t x (bits t x k) ∧
    wfollow t x (bits t x k) = run t x k := by
  induction k with
  | zero => intros; simp [bits, WValid, wfollow, run]
  | succ k ih =>
    intro t x hx
    obtain ⟨h1,h2⟩ := step t x hx
    obtain ⟨hl,hb,hv,he⟩ := ih (t+1) (2*x % (t+1))
      (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
    rw [bits]
    refine ⟨by simp [hl], ?_, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with h | h
      · rw [h]; unfold bit; split <;> simp
      · exact hb q h
    · rw [WValid,h2]
      exact ⟨h1,hv⟩
    · rw [wfollow,h2,he,restart]

theorem run_affine (t x k : Nat) (hx : x ≤ t) :
    run t x k + Cw (bits t x k)*t + Dw (bits t x k) = 2^k*x := by
  obtain ⟨hl,_,hv,he⟩ := bridge k t x hx
  have h := wfollow_affine _ _ _ hv
  rwa [hl,he] at h

example : bits 12 2 5 = [0,0,1,0,0] := by decide
end RumorH1.Bits
