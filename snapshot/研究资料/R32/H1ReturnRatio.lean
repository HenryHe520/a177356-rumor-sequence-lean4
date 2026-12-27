import H1MirrorCount

namespace RumorH1.ReturnRatio
open RumorH1 RumorH1.Columns RumorH1.KernelSplit RumorH1.UnitChain
  RumorH1.SignedTail RumorH1.CarryBounds RumorH1.RecordChain
  RumorH1.Adjacent RumorH1.TailResidues RumorH1.RecordGain

def A (s : Nat → Nat) (n : Nat) := Low (s 0) (s n - s 0)
def B (s : Nat → Nat) (n : Nat) := col (s 0) 1 (s n - s 0) 1

private theorem first_one {u v} (hu : 1 ≤ u) (he : Edge u v) :
    K1 u (v-u) = 1 := by
  have h := (split_at_first hu (by omega) (by omega) (edge_first hu he).2 0).2
  rw [Nat.add_zero,K1,col_nil,col_nil,if_pos rfl,if_neg (by omega : u+(v-u)+1 ≠ 1),
      Nat.add_zero] at h
  exact h

theorem unit_column {s} (hc : Chain s) (n : Nat) : B s (n+1) = 2^n := by
  have hh := (chain_rows hc).2.1
  have aux : ∀ j i : Nat, K1 (s i) (s (i+(j+1))-s i) = 2^j := by
    intro j
    induction j with
    | zero =>
      intro i
      have := (chain_run hc i).2.1.1
      exact first_one (by omega) (hh i)
    | succ j ih =>
      intro i
      have := (chain_run hc i).2.1.1
      have he := hh i
      have hp := he.1
      have hlt : ∀ l, s (i+1) < s (i+1+(l+1)) := by
        intro l
        induction l with
        | zero => exact (hh _).1
        | succ l hl => exact Nat.lt_trans hl (hh _).1
      have := hlt j
      rw [show i+(j+1+1)=i+1+(j+1) by omega,
          show s (i+1+(j+1))-s i=s (i+1)-s i+(s (i+1+(j+1))-s (i+1)) by omega,
          shift_unit (by omega) he (by omega), ih, Nat.pow_succ, Nat.mul_comm]
  have := hc.1.1
  have := (chain_run hc (n+1)).1
  have h := aux n 0
  rw [Nat.zero_add,k1_low (by omega) (by omega)] at h
  exact h

theorem zero_column_step {s} (hc : Chain s) (n : Nat) :
    A s (n+2) = A s (n+1) + B s (n+1) * digit s (n+1) := by
  rw [unit_column hc,real_digit hc]
  exact gain hc n

theorem shifted_mass {s} (hc : Chain s) (n : Nat) :
    mass (digit s) (n+1) = digit s 0 + 2*A s (n+1) := by
  induction n with
  | zero =>
    have := hc.1.1
    have h := (edge_link (by omega) ((chain_rows hc).2.1 0)).mp (hc.2 0)
    simp [mass,A,h]
  | succ n ih =>
    rw [mass,ih,zero_column_step hc,unit_column hc,Nat.pow_succ,Nat.mul_add,
        Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.add_assoc]

def Thin (s : Nat → Nat) : Prop :=
  ∀ L N : Nat, ∃ n, N ≤ n ∧ L*A s (n+1) < B s (n+1)

theorem lattice_floor {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q)
    (ha : HasRatio (s 0) q) :
    ∃ N, ∀ n, N ≤ n → B s (n+1) ≤ 2*q*A s (n+1) := by
  obtain ⟨a,b,hr⟩ := ha
  obtain ⟨N,D,hD,he⟩ := carry_of_ratio (frequent_of_often hm) hq
    ((ratio_iff (chain_rows hc) q a b).mp hr)
  refine ⟨N + q*digit s 0 + a,?_⟩
  intro n hn
  have hw := he (n+1) (by omega)
  have hp := Nat.mul_le_mul_left (2^(n+1)) (hD (n+1) (by omega)).1
  rw [Nat.mul_one] at hp
  rw [shifted_mass hc,Nat.mul_add,← Nat.mul_assoc q 2,Nat.mul_comm q 2] at hw
  have hl : n < 2^n := Nat.lt_two_pow_self
  rw [unit_column hc]
  rw [Nat.pow_succ] at hp hw
  omega

theorem thin_irrational {s} (hc : Chain s) (hm : Often s) (ht : Thin s) :
    ∀ q, 1 ≤ q → ¬ HasRatio (s 0) q := by
  intro q hq ha
  obtain ⟨N,h⟩ := lattice_floor hc hm hq ha
  obtain ⟨n,hn,hl⟩ := ht (2*q) N
  exact Nat.not_lt_of_le (h n hn) hl

end RumorH1.ReturnRatio
