import H1Dyadic

/-!
A family of exact matches of length 2*p-1 at lag p on a single orbit.
This concerns finite prefixes only, not nontermination.
-/
namespace RumorH1.Sharp
open RumorH1.Bits RumorH1.Dyadic

def start (p : Nat) := 2^p * (2*p) - 3*p

theorem zeros (t x k : Nat) (h : 2^k * x ≤ t) :
    bits t x k = List.replicate k 0 ∧ run t x k = 2^k * x := by
  induction k generalizing t x with
  | zero => simp [bits,run]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc] at h
    have hlow : 2*x < t+1 := by
      have := Nat.mul_le_mul_right (2*x) (Nat.one_le_two_pow (n:=k))
      omega
    obtain ⟨hb,hr⟩ := ih (t+1) (2*x) (by omega)
    rw [bits,restart, Nat.mod_eq_of_lt hlow, hb, hr, Nat.pow_succ, Nat.mul_assoc]
    simp [bit,hlow,List.replicate_succ]

theorem block (t x p : Nat) (hp : 2 ≤ p)
    (h : 2^(p-1)*x ≤ t) (hw : t+p ≤ 2^p*x) :
    bits t x p = List.replicate (p-1) 0 ++ [1] ∧
    run t x p = 2^p*x - (t+p) := by
  obtain ⟨hb,hr⟩ := zeros t x (p-1) h
  have he : p-1+1=p := by omega
  have hm : 2^p*x = 2*(2^(p-1)*x) := by
    calc
      _ = 2^(p-1+1)*x := by rw [he]
      _ = _ := by rw [Nat.pow_succ, Nat.mul_comm (2^(p-1)), Nat.mul_assoc]
  have bs := bits_append t x (p-1) 1
  have rs := run_add t x (p-1) 1
  rw [he,hb,hr] at bs
  rw [he,hr] at rs
  have ht : t+(p-1)+1=t+p := by omega
  have hbit : bit (t+(p-1)) (2^(p-1)*x) = 1 := by
    unfold bit
    rw [if_neg (by omega)]
  rw [bs,rs,run_one_of_bit_one (by omega) hbit]
  constructor
  · rw [bits,hbit,bits]
  · omega

def MatchAt (u x p l : Nat) : Prop :=
  bits u x l = bits (u+p) (run u x p) l

theorem exact_match (p : Nat) (hp : 2 ≤ p) :
    let u := start p
    2*p ≤ u ∧ MatchAt u (2*p) p (2*p-1) ∧
    ¬ MatchAt u (2*p) p (2*p) ∧
    0 < run u (2*p) (p+(p+p)) ∧ u+3*p = 2^p*(2*p) := by
  let u := start p
  have he : 2^p * (2*p) = 2*(2^p*p) := by grind
  have he' : 2^(p-1)*(2*p) = 2^p*p := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ, show (p-1).succ=p by omega]
  have hm : 4*p ≤ 2^p*p := Nat.mul_le_mul_right p
    (Nat.pow_le_pow_right (by decide : 0 < 2) hp)
  have hu : u+3*p = 2^p*(2*p) := by unfold u start; omega
  obtain ⟨b1,r1⟩ := block u (2*p) p hp (by omega) (by omega)
  obtain ⟨b2,r2⟩ := block (u+p) (2*p) p hp (by omega) (by omega)
  rw [show 2^p*(2*p)-(u+p)=2*p by omega] at r1
  rw [show 2^p*(2*p)-(u+p+p)=p by omega] at r2
  obtain ⟨b3,r3⟩ := zeros (u+p+p) p p (by omega)
  have bp : bits (u+p+p) p (p-1) = List.replicate (p-1) 0 :=
    (zeros (u+p+p) p (p-1) (by
      have : 2^(p-1)*p ≤ 2^(p-1)*(2*p) := Nat.mul_le_mul_left _ (by omega)
      omega)).1
  change 2*p ≤ u ∧ MatchAt u (2*p) p (2*p-1) ∧
    ¬ MatchAt u (2*p) p (2*p) ∧
    0 < run u (2*p) (p+(p+p)) ∧ u+3*p = 2^p*(2*p)
  refine ⟨by omega, ?_, ?_, ?_, hu⟩
  · unfold MatchAt
    rw [show 2*p-1=p+(p-1) by omega, r1, bits_append, bits_append (u+p) (2*p) p,
      r1,r2,b1,b2,bp]
    have ht := bits_take (u+p) (2*p) (show p-1 ≤ p by omega)
    rw [b2] at ht
    rw [← ht]
    simp
  · unfold MatchAt
    intro eq
    rw [r1] at eq
    have bl := bits_append u (2*p) p p
    have br := bits_append (u+p) (2*p) p p
    rw [r1, show p+p=2*p by omega] at bl
    rw [r2, show p+p=2*p by omega] at br
    rw [bl,br,b1,b2,b3] at eq
    have hc := List.append_cancel_left eq
    have ht := congrArg (fun l : List Nat => l[p-1]?) hc
    simp [show p-1 < p by omega] at ht
  · rw [run_add u (2*p) p (p+p),r1,run_add (u+p) (2*p) p p,r2,r3]
    omega

/-- The bit length h of H+1 is encoded by the two bounding powers.
Every a >= 5 contradicts the proposed 2L <= 3h. -/
theorem stronger_bound_fails (a : Nat) (ha : 5 ≤ a) :
    let p := 2^a
    let u := start p
    let L := 2*p-1
    let h := p+a+2
    let H := u+p+L
    2*p ≤ u ∧ MatchAt u (2*p) p L ∧ ¬ MatchAt u (2*p) p (L+1) ∧
      0 < run u (2*p) (p+(p+p)) ∧
      2^(h-1) = H+1 ∧ H+1 < 2^h ∧ 3*h < 2*L := by
  have hg : 3*a+8 < 2^a := by
    induction a with
    | zero => omega
    | succ n ih =>
      by_cases hn : 5 ≤ n
      · have h := ih hn
        rw [Nat.pow_succ]
        omega
      · rw [show n = 4 by omega]
        decide
  let p := 2^a
  have hp : 2 ≤ p := by unfold p; omega
  obtain ⟨hs,hm,hn,hpos,he⟩ := exact_match p hp
  have hpow : 2^(p+a+1) = 2^p*(2*p) := by
    rw [Nat.pow_succ, Nat.pow_add, Nat.mul_assoc, Nat.mul_comm (2^a) 2]
  have hpow2 : 2^(p+a+2) = 2^p*(2*p)*2 := by
    rw [Nat.pow_succ,hpow]
  dsimp only
  change 2*p ≤ start p ∧ MatchAt (start p) (2*p) p (2*p-1) ∧
      ¬ MatchAt (start p) (2*p) p (2*p-1+1) ∧
      0 < run (start p) (2*p) (p+(p+p)) ∧
      2^(p+a+2-1) = start p+p+(2*p-1)+1 ∧
      start p+p+(2*p-1)+1 < 2^(p+a+2) ∧ 3*(p+a+2) < 2*(2*p-1)
  rw [show p+a+2-1=p+a+1 by omega, show 2*p-1+1=2*p by omega]
  change 3*a+8 < p at hg
  exact ⟨hs,hm,hn,hpos,by omega,by omega,by omega⟩

/-- Integer form of sharpness: for each k>0 the family attains
L/h > 2 - 1/k. The first conjunct supplies the exact match witness. -/
theorem approach_two (k : Nat) (hk : 1 ≤ k) :
    ∃ a : Nat, 5 ≤ a ∧
      (let p := 2^a
       let u := start p
       let L := 2*p-1
       let h := p+a+2
       let H := u+p+L
       2*p ≤ u ∧ MatchAt u (2*p) p L ∧ ¬ MatchAt u (2*p) p (L+1) ∧
         0 < run u (2*p) (p+(p+p)) ∧
         2^(h-1) = H+1 ∧ H+1 < 2^h ∧ k*(2*h-L) < h) := by
  have sq : ∀ n : Nat, 4 ≤ n → n*n ≤ 2^n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn
      by_cases h : 4 ≤ n
      · have hh := ih h
        have hm := Nat.mul_le_mul_right n h
        rw [Nat.pow_succ, Nat.succ_mul, Nat.mul_succ]
        omega
      · rw [show n = 3 by omega]
        decide
  let a := 4*k+6
  have ha : 5 ≤ a := by unfold a; omega
  obtain ⟨hs,hm,hn,hpos,he,hh,_⟩ := stronger_bound_fails a ha
  refine ⟨a,ha,hs,hm,hn,hpos,he,hh,?_⟩
  have bound : k*(2*a+5) ≤ a*a := by
    calc
      _ ≤ k*(4*a) := Nat.mul_le_mul_left _ (by omega)
      _ = (4*k)*a := by grind
      _ ≤ a*a := Nat.mul_le_mul_right _ (by unfold a; omega)
  have hb := Nat.le_trans bound (sq a (by omega))
  have hp : 1 ≤ 2^a := Nat.one_le_two_pow
  change k*(2*(2^a+a+2)-(2*2^a-1)) < 2^a+a+2
  rw [show 2*(2^a+a+2)-(2*2^a-1) = 2*a+5 by omega]
  omega

end RumorH1.Sharp
