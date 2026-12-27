import H1TaggedGrowth

namespace RumorH1.CarryTemplate
open RumorH1 RumorH1.UnitChain RumorH1.SignedTail RumorH1.CarryBounds
  RumorH1.RecordChain

def rem1 (q d : Nat) := (d-1)%q+1
def extra (q d : Nat) := (d-1)/q

def Template (q : Nat) (r e : Nat → Nat) (N : Nat) : Prop :=
  ∀ i, N ≤ i → 1 ≤ r i ∧ r i ≤ q ∧ e i ≤ 1 ∧
      2*r (i+1)=r i+q*e i

def Adjustment (c e a : Nat → Nat) (N : Nat) : Prop :=
  ∀ i, N ≤ i → c i+a i=e i+2*a (i+1)

theorem split_carry {q d : Nat} (hq : 1 ≤ q) (hd : 1 ≤ d) :
    1 ≤ rem1 q d ∧ rem1 q d ≤ q ∧ d=rem1 q d+q*extra q d := by
  have := Nat.mod_lt (d-1) hq
  have := Nat.mod_add_div (d-1) q
  unfold rem1 extra
  omega

theorem normalize {q c D N} (hq : 1 ≤ q) (hc : Carry c q D N) :
    ∃ r e a, Template q r e N ∧ Adjustment c e a N ∧
      ∀ i, N ≤ i → D i=r i+q*a i := by
  let r := fun i => rem1 q (D i)
  let a := fun i => extra q (D i)
  let e := fun i => c i+a i-2*a (i+1)
  have hs : ∀ i, N ≤ i → 1 ≤ r i ∧ r i ≤ q ∧ D i=r i+q*a i :=
    fun i hi => split_carry hq (hc i hi).1
  have hstep : ∀ i, N ≤ i → e i ≤ 1 ∧ 2*r (i+1)=r i+q*e i ∧
      c i+a i=e i+2*a (i+1) := by
    intro i hi
    obtain ⟨h1,h2,h3⟩ := hs i hi
    obtain ⟨h4,h5,h6⟩ := hs (i+1) (by omega)
    have he := (hc i hi).2
    rw [h3,h6,Nat.mul_add,Nat.mul_left_comm 2 q] at he
    have hl : 2*a (i+1) ≤ c i+a i := by
      apply Classical.byContradiction
      intro hn
      have hh := Nat.mul_le_mul_left q (by omega : c i+a i+1 ≤ 2*a (i+1))
      rw [Nat.mul_succ,Nat.mul_add q (c i)] at hh
      omega
    have ha : c i+a i=e i+2*a (i+1) := by unfold e; omega
    have hb := congrArg (fun x => q*x) ha
    simp only [Nat.mul_add] at hb
    have hu : e i ≤ 1 := by
      apply Classical.byContradiction
      intro hn
      have hh := Nat.mul_le_mul_left q (by omega : 2 ≤ e i)
      omega
    exact ⟨hu,by omega,ha⟩
  exact ⟨r,e,a,fun i hi => ⟨(hs i hi).1,(hs i hi).2.1,(hstep i hi).1,(hstep i hi).2.1⟩,
    fun i hi => (hstep i hi).2.2,fun i hi => (hs i hi).2.2⟩

theorem lift_carry {q c r e a N} (ht : Template q r e N) (ha : Adjustment c e a N) :
    Carry c q (fun i => r i+q*a i) N := by
  intro i hi
  obtain ⟨hp,_,_,he⟩ := ht i hi
  have hh := congrArg (fun x => q*x) (ha i hi)
  simp only [Nat.mul_add] at hh
  rw [Nat.mul_left_comm q 2] at hh
  dsimp only
  constructor
  · omega
  · rw [Nat.mul_add]; omega

theorem real_iff {s q} (hc : Chain s) (hm : Often s) (hq : 1 ≤ q) :
    HasRatio (s 0) q ↔ ∃ N r e a, Template q r e N ∧ Adjustment (digit s) e a N := by
  rw [ratio_carry (chain_rows hc) hm hq]
  constructor
  · rintro ⟨N,D,hd⟩
    obtain ⟨r,e,a,ht,ha,_⟩ := normalize hq hd
    exact ⟨N,r,e,a,ht,ha⟩
  · rintro ⟨N,r,e,a,ht,ha⟩
    exact ⟨N,_,lift_carry ht ha⟩

def err (c e : Nat → Nat) (i : Nat) := c i-e i+(e i-c i)
def diff (c e : Nat → Nat) (i : Nat) := if c i=e i then 0 else 1

theorem exact_cost {c e a N} (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat) :
    count c i n+2*a i = count e i n+count a i n+2*a (i+n) := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := ha (i+n) (by omega)
    simp only [count,← Nat.add_assoc i n 1]; omega

theorem deviation {c e a N} (ha : Adjustment c e a N) {i} (hi : N ≤ i) (n : Nat) :
    count (err c e) i n+3*count e i n+4*a (i+n) ≤ 3*count c i n+4*a i ∧
    count (diff c e) i n+2*count e i n+3*a (i+n) ≤ 2*count c i n+3*a i := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have := ha (i+n) (by omega)
    simp only [count,← Nat.add_assoc i n 1,err,diff]
    split <;> omega

end RumorH1.CarryTemplate
