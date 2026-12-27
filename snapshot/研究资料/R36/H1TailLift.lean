import H1PairDebt

namespace PairDebt

/-- The list is the chronological quotient word, ending at first death. -/
inductive Path : Nat → Nat → List Nat → Prop where
  | stop (m : Nat) : Path m 0 []
  | step {m x b y w} (hp : 0 < x) (hx : x < m) (hb : b ≤ 1)
      (he : 2*x=(m+1)*b+y) (hy : y<m+1)
      (ht : Path (m+1) y w) : Path m x (b::w)

def code : List Nat → Nat
  | [] => 0
  | b::w => 2^w.length*b+code w

theorem dies {m x w} (p : Path m x w) : run m x w.length=0 := by
  induction p with
  | stop => rfl
  | @step m x b y w hp hx hb he hy ht ih =>
    have hm : 2*x%(m+1)=y := by
      rw [he,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy]
    rw [List.length_cons,restart,hm]
    exact ih

theorem code_small {m x w} (p : Path m x w) : code w < 2^w.length := by
  induction p with
  | stop => decide
  | @step m x b y w hp hx hb he hy ht ih =>
    rw [List.length_cons,code,Nat.pow_succ]
    have := Nat.mul_le_mul_left (2^w.length) hb
    omega

theorem transport {m x w} (p : Path m x w) {D e : Nat} (hd : 0<D)
    (he : 2^w.length*e=D*code w) : Path (m+D) (x+e) w := by
  have el : e<D := by
    have h := Nat.mul_lt_mul_of_pos_left (code_small p) hd
    rw [← he,Nat.mul_comm D] at h
    exact Nat.lt_of_mul_lt_mul_left h
  induction p generalizing e with
  | stop =>
    simp [code] at he
    rw [he,Nat.zero_add]
    exact .stop _
  | @step m x b y w hp hx hb h hy ht ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,code,Nat.mul_add,
        Nat.mul_left_comm D (2^w.length) b] at he
    have hf : D*b ≤ 2*e := by
      exact Nat.le_of_mul_le_mul_left (by omega : 2^w.length*(D*b) ≤ 2^w.length*(2*e))
        (Nat.pow_pos (by decide))
    let v := 2*e-D*b
    have hv : 2^w.length*v=D*code w := by
      unfold v; rw [Nat.mul_sub]; omega
    have hvl : v<D := by
      have hl := Nat.mul_lt_mul_of_pos_left (code_small ht) hd
      rw [← hv,Nat.mul_comm D] at hl
      exact Nat.lt_of_mul_lt_mul_left hl
    have hn := ih hv hvl
    rw [show m+1+D=m+D+1 by omega] at hn
    refine .step (by omega) (by omega) hb ?_ (by omega) hn
    rw [show m+D+1=m+1+D by omega,Nat.add_mul]
    unfold v
    omega

theorem quiet {m x k : Nat} (hx : 0<x) (h : 2^k*x < m+k)
    {w} (hp : Path (m+k) (2^k*x) w) :
    Path m x (List.replicate k 0 ++ w) := by
  induction k generalizing w with
  | zero => simpa using hp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2 x] at h hp
    have h1 : 0 < 2^k*x := Nat.mul_pos (Nat.pow_pos (by decide)) hx
    have h0 : 2^k*x<m+k := by omega
    have ht : Path (m+k) (2^k*x) (0::w) :=
      .step h1 h0 (by decide) (by rw [Nat.mul_zero]; omega) h hp
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact ih h0 ht

theorem lift {m w k D} (p : Path m 1 w) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hd : 0 < D) (he : 2^w.length*(2^k-1)=D*code w) :
    k<D ∧ Path (m+D-k) 1 (List.replicate k 0 ++ w) := by
  have h1 := Nat.mul_lt_mul_of_pos_left (code_small p) hd
  rw [← he,Nat.mul_comm D] at h1
  have hl : 2^k-1<D := Nat.lt_of_mul_lt_mul_left h1
  have hk' : k<2^k := Nat.lt_two_pow_self
  have hh := transport p hd he
  rw [show 1+(2^k-1)=2^k by omega] at hh
  refine ⟨by omega,quiet (by decide) (by rw [Nat.mul_one]; omega) ?_⟩
  rw [show m+D-k+k=m+D by omega,Nat.mul_one]
  exact hh

end PairDebt
