import H1PeriodicDigits

namespace RumorH1.PeriodTest
open RumorH1 RumorH1.SignedTail RumorH1.CarryBounds RumorH1.CarryTemplate
  RumorH1.RecordChain RumorH1.UnitChain RumorH1.RareSpikes RumorH1.PeriodicDigits

def mismatch (c : Nat → Nat) (k : Nat) := diff c (fun j => c (j+k))

theorem count_add (c : Nat → Nat) (i a b : Nat) :
    count c i (a+b)=count c i a+count c (i+a) b := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    rw [← Nat.add_assoc,count,ih,count,← Nat.add_assoc i a b,Nat.add_assoc]

theorem prefix_le (c : Nat → Nat) (i n k : Nat) :
    count c i n ≤ count c i (n+k) ∧ count c (i+k) n ≤ count c i (n+k) := by
  have h := count_add c i k n
  rw [Nat.add_comm k n] at h
  have := count_add c i n k
  omega

theorem local_bound {c e : Nat → Nat} {i k : Nat}
    (hper : ∀ j, i ≤ j → e (j+k)=e j) (n : Nat) :
    count (mismatch c k) i n ≤ count (diff c e) i n + count (diff c e) (i+k) n := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have h : mismatch c k (i+n) ≤ diff c e (i+n)+diff c e (i+k+n) := by
      simp only [mismatch,diff]
      rw [show i+k+n=i+n+k by omega,hper _ (by omega)]
      split <;> split <;> split <;> omega
    simp only [count]; omega

theorem window {c e : Nat → Nat} {i k : Nat}
    (hper : ∀ j, i ≤ j → e (j+k)=e j) (n : Nat) :
    count (mismatch c k) i n ≤ 2*count (diff c e) i (n+k) := by
  have := local_bound (c:=c) hper n
  have := prefix_le (diff c e) i n k
  omega

theorem necessary {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (hr : HasRatio (s 0) q) :
    ∃ N B, ∀ k, q ∣ 2^k-1 → ∀ n,
      2^count (mismatch (digit s) k) N n ≤ B*(bill q (digit s) N (n+k))^4 := by
  obtain ⟨N,D,hD⟩ := (ratio_carry (chain_rows hc) hm hq).mp hr
  obtain ⟨r,e,ht,he⟩ := disagreement hq hD
  refine ⟨N,2^2*(height q (D N))^4,?_⟩
  intro k hk n
  have hw := window (c:=digit s) (k:=k) (i:=N) (e:=e) (fun j hj => period ht hk hj) n
  have hd := he N (Nat.le_refl _) (n+k)
  have hh : high q D N ≤ 1 := by unfold high; split <;> omega
  have hle : count (mismatch (digit s) k) N n ≤
      2+count (high q D) (N+1) (n+k)*4 := by omega
  have hb := spent hD (Nat.le_refl N) (n+k)
  have ha : 2^count (high q D) (N+1) (n+k) ≤ height q (D N)*bill q (digit s) N (n+k) := by
    have hx := Nat.mul_le_mul_left (2^count (high q D) (N+1) (n+k))
      (show 1 ≤ height q (D (N+(n+k))) by unfold height; omega)
    rw [Nat.mul_one] at hx; omega
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 4)

end RumorH1.PeriodTest
