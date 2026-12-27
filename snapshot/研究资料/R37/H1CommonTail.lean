import H1TailLift

namespace PairDebt

theorem compose (t x i j : Nat) :
    run t x (i+j) = run (t+i) (run t x i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,run,ih,run,Nat.add_assoc t i j]

theorem join_at {T U a b : Nat} (ha : T+a=U+b)
    (hz : run T 1 a=run U 1 b) (k : Nat) :
    run U 1 (b+k)=run T 1 (a+k) := by
  rw [compose,compose T,ha,hz]

theorem transfer {T U a b : Nat} (ha : T+a=U+b)
    (hz : run T 1 a=run U 1 b) (ht : ∃ k, run T 1 k=0) :
    ∃ k, run U 1 k=0 := by
  obtain ⟨k,h⟩ := ht
  have hzero (i : Nat) : run T 1 (k+i)=0 := by
    induction i with
    | zero => exact h
    | succ i ih => rw [← Nat.add_assoc,run,ih,Nat.mul_zero,Nat.zero_mod]
  exact ⟨b+k,by rw [join_at ha hz,Nat.add_comm a k,hzero]⟩

theorem odd_tail {m x w} (p : Path m x w) (hx : 0<x) :
    code w % 2=1 := by
  induction p with
  | stop => omega
  | @step m x b y w hp hr hb he hy ht ih =>
    cases w with
    | nil =>
      have yz : y=0 := dies ht
      have : b=1 := by
        apply Classical.byContradiction
        intro hn
        rw [show b=0 by omega,Nat.mul_zero] at he
        omega
      simp [code,this]
    | cons c v =>
      have h : 0<y := by cases ht; assumption
      have e := ih h
      rw [code,List.length_cons,Nat.pow_succ,Nat.mul_right_comm,Nat.add_comm,
          Nat.add_mul_mod_self_right]
      exact e

theorem offset {m x w} (p : Path m x w) {D y}
    (q : Path (m+D) y w) :
    2^w.length*y=2^w.length*x+D*code w := by
  induction p generalizing y with
  | stop =>
    cases q
    simp [code]
  | @step m x b x' w hp hr hb he hy ht ih =>
    cases q with
    | @step _ _ _ y' _ _ _ _ he' _ ht' =>
      rw [show m+D+1=m+1+D by omega] at ht' he'
      have h := ih ht'
      rw [List.length_cons,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc,he',he,
          Nat.add_mul,Nat.mul_add (2^w.length),Nat.mul_add (2^w.length),
          Nat.mul_add (2^w.length),code,Nat.mul_add D,Nat.mul_left_comm D (2^w.length) b]
      omega

theorem translate_iff {m x w} (p : Path m x w) (hx : 0<x) (D y : Nat) :
    Path (m+D) y w ↔ ∃ q, D=q*2^w.length ∧ y=x+q*code w := by
  constructor
  · intro hy
    have h := offset p hy
    have hd : 2^w.length ∣ D*code w :=
      ⟨y-x,by rw [Nat.mul_sub];omega⟩
    have hc : Nat.Coprime (2^w.length) (code w) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec 2 _,odd_tail p hx]
      decide
    obtain ⟨q,hq⟩ := hc.dvd_of_dvd_mul_right hd
    refine ⟨q,by rw [Nat.mul_comm];exact hq,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w.length)
    rw [h,hq,Nat.mul_add,Nat.mul_assoc]
  · rintro ⟨q,hq,hy⟩
    rw [hq,hy]
    cases q with
    | zero => simpa using p
    | succ q =>
      apply transport p (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _))
      rw [Nat.mul_comm (q+1) (2^w.length),Nat.mul_assoc]

theorem shifted_death {T U a b q : Nat} {w : List Nat}
    (p : Path (T+a) (run T 1 a) w) (hx : 0<run T 1 a)
    (ha : U+b=T+a+q*2^w.length) (hy : run U 1 b=run T 1 a+q*code w) :
    run U 1 (b+w.length)=0 := by
  rw [compose,ha]
  exact dies ((translate_iff p hx _ _).mpr ⟨q,rfl,hy⟩)

theorem pack {m x w} (p : Path m x w) (hx : 0<x) {D y k : Nat}
    (z : Path (m+D) y w) (hm : x % 2^k = y % 2^k) :
    2^(w.length+k) ∣ D := by
  obtain ⟨q,hq,rfl⟩ := (translate_iff p hx _ _).mp z
  have he := Nat.mod_add_div x (2^k)
  have hf := Nat.mod_add_div (x+q*code w) (2^k)
  have hd : 2^k ∣ q*code w := by
    refine ⟨(x+q*code w)/2^k-x/2^k,?_⟩
    rw [Nat.mul_sub]
    omega
  have hc : Nat.Coprime (2^k) (code w) := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec 2 _,odd_tail p hx]
    decide
  rw [hq,Nat.pow_add,Nat.mul_comm q]
  exact Nat.mul_dvd_mul_left _ (hc.dvd_of_dvd_mul_right hd)

theorem unique_entry {m x w} (p : Path m x w) (hx : 0<x) {D y k : Nat}
    (z : Path (m+D) y w) (hm : x % 2^k = y % 2^k)
    (bound : D < 2^(w.length+k)) : D=0 ∧ x=y := by
  have h : D=0 := by
    by_cases e : D=0
    · exact e
    · have := Nat.le_of_dvd (show 0<D by omega) (pack p hx z hm)
      omega
  have e := offset p z
  rw [h,Nat.zero_mul,Nat.add_zero] at e
  exact ⟨h,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos w.length) e.symm⟩

end PairDebt
