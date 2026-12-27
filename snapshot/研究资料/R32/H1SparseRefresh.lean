import H1ZeroWindows

namespace RumorH1.SparseRefresh
open RumorH1 RumorH1.UnitChain RumorH1.SignedTail RumorH1.CarryBounds
  RumorH1.RecordChain RumorH1.ZeroWindows

def Rare (c : Nat → Nat) : Prop :=
  ∃ M, ∀ L b, ∃ n, L*(marks c 0 n+1)+b < n ∧ count c 0 n ≤ M*n

private theorem suffix {c : Nat → Nat} (i n : Nat) :
    marks c i n ≤ marks c 0 (i+n) ∧ count c i n ≤ count c 0 (i+n) := by
  have aux : ∀ j a, marks c (a+j) n ≤ marks c a (j+n) ∧
      count c (a+j) n ≤ count c a (j+n) := by
    intro j
    induction j with
    | zero => intro a; simp
    | succ j ih =>
      intro a
      have := ih (a+1)
      rw [show a+(j+1)=a+1+j by omega,show j+1+n=j+n+1 by omega,marks, count_cons]
      omega
  simpa using aux i 0

theorem eventual_budget {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (ha : HasRatio (s 0) q) (r : Nat) :
    ∃ b, ∀ n, 2^r*n ≤ q*count (digit s) 0 n + b +
        2^r*((r+1)*(marks (digit s) 0 n+1)) := by
  obtain ⟨N,D,hD⟩ := (ratio_carry (chain_rows hc) hm hq).mp ha
  refine ⟨2^r*N+2*D N,fun n => ?_⟩
  by_cases h : n ≤ N
  · have := Nat.mul_le_mul_left (2^r) h
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ n)
  obtain ⟨hmk,hct⟩ := suffix (c := digit s) N k
  have h1 := Nat.mul_le_mul_left q hct
  have h2 := Nat.mul_le_mul_left (2^r) (Nat.mul_le_mul_left (r+1) (Nat.add_le_add_right hmk 1))
  have h3 := refresh_bound hD k r (Nat.le_refl N)
  rw [Nat.mul_add (2^r) N k]
  omega

theorem rare_irrational {s} (hc : Chain s) (hm : Often s) (hs : Rare (digit s)) :
    ∀ q, 1 ≤ q → ¬ HasRatio (s 0) q := by
  intro q hq ha
  obtain ⟨M,hM⟩ := hs
  let r := q*M
  have hr : r+1 ≤ 2^r := Nat.lt_two_pow_self
  obtain ⟨b,hb⟩ := eventual_budget hc hm hq ha r
  obtain ⟨n,hn,hn'⟩ := hM (2^r*(r+1)) b
  have h := hb n
  have h1 := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at h1
  have h2 := Nat.mul_le_mul_left q hn'
  rw [← Nat.mul_assoc] at h2
  rw [Nat.mul_assoc] at hn
  change q*count (digit s) 0 n ≤ r*n at h2
  omega

end RumorH1.SparseRefresh
