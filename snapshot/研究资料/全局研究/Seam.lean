import PowerWindow

/- Read both portions of the quotient word backwards.  The initial run of
   a clipped word may have length one.  Its last run need not end here. -/
namespace Seam

structure Run where
  last : Nat
  len : Nat
  first : Bool

def start : Run := ⟨0, 0, true⟩

def push (s : Run) (b : Nat) : Run :=
  if s.len = 0 then ⟨b,1,true⟩
  else if s.last = b then ⟨b,s.len+1,s.first⟩ else ⟨b,1,false⟩

def ok (lo hi : Nat) (s : Run) (b : Nat) : Bool :=
  (s.first || s.last == b || s.len != 1) &&
  decide ((push s b).len ≤ (if b = 0 then lo else hi))

def clean (lo hi : Nat) (w : Nat → Nat) (i : Nat) : Nat → Run → Prop
  | 0, _ => True
  | n+1, s => ok lo hi s (w i) = true ∧ clean lo hi w (i+1) n (push s (w i))
termination_by n _ => n

def total (i c b : Nat) := c + (i+1)*b + 1

def search (lo hi : Nat) : Nat → Nat → Nat → Run → Run → Bool
  | 0, _, _, _, _ => true
  | n+1, i, c, s, t =>
    let branch := fun b =>
      let v := total i c b % 2
      ok lo hi s b && ok lo hi t v &&
        search lo hi n (i+1) (total i c b / 2) (push s b) (push t v)
    branch 0 || branch 1

structure Pair (M l : Nat) (a d u v : Nat → Nat) : Prop where
  bitU : ∀ i < l, u i ≤ 1
  bitV : ∀ i < l, v i ≤ 1
  past : ∀ i < l, 2*a (i+1)+(i+1)*u i = a i+M*u i
  future : ∀ i < l, d i = 2*d (i+1) + v i

theorem trace {M l lo hi : Nat} {a d u v : Nat → Nat}
    (h : Pair M l a d u v) (n i c : Nat) (s t : Run)
    (hn : i+n ≤ l) (hm : 2^n ∣ M)
    (hc : ∃ z, a i+c = d i+1+2^n*z)
    (hu : clean lo hi u i n s) (hv : clean lo hi v i n t) :
    search lo hi n i c s t = true := by
  induction n generalizing i c s t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨z,hz⟩ := hc
    obtain ⟨q,hq⟩ := hm
    have hj : i < l := by omega
    have hp := h.past i hj
    have hf := h.future i hj
    have hb := h.bitV i hj
    have eq : 2*a (i+1)+total i c (u i) =
        2*d (i+1)+2+v i+2*(2^n*(z+q*u i)) := by
      rw [hq, Nat.pow_succ, Nat.mul_comm (2^n), Nat.mul_assoc 2 (2^n),
        Nat.mul_assoc 2 (2^n*q), Nat.mul_assoc (2^n) q] at hp
      rw [Nat.pow_succ, Nat.mul_comm (2^n), Nat.mul_assoc 2 (2^n)] at hz
      rw [Nat.mul_add (2^n), Nat.mul_add 2]
      unfold total
      omega
    have vv : total i c (u i) % 2 = v i := by omega
    have next : ∃ z, a (i+1)+total i c (u i)/2 = d (i+1)+1+2^n*z := by
      exact ⟨z+q*u i, by omega⟩
    rw [clean] at hu hv
    have k := ih (i+1) (total i c (u i)/2) _ _ (by omega)
      (by exact ⟨2*q, by rw [hq, Nat.pow_succ, Nat.mul_assoc]⟩)
      next hu.2 hv.2
    have go : (ok lo hi s (u i) && ok lo hi t (total i c (u i)%2) &&
        search lo hi n (i+1) (total i c (u i)/2) (push s (u i))
        (push t (total i c (u i)%2))) = true := by
      rw [vv,hu.1,hv.1,k]; rfl
    have bu := h.bitU i hj
    rw [search]
    rcases (show u i = 0 ∨ u i = 1 by omega) with h0|h1
    · rw [h0] at go
      exact Bool.or_eq_true_iff.mpr (.inl go)
    · rw [h1] at go
      exact Bool.or_eq_true_iff.mpr (.inr go)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem empty44 : search 4 4 25 0 0 start start = false := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem empty35 : search 3 5 25 0 0 start start = false := by decide +kernel

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem empty53 : search 5 3 25 0 0 start start = false := by decide +kernel

#print axioms trace
#print axioms empty44
#print axioms empty35
#print axioms empty53

def left (M : Nat) (b : Nat → Nat) (i : Nat) := b (M-1-i)
def right (M k : Nat) (b : Nat → Nat) (i : Nat) := b (M+(k-1-i)+1)
def afterM (M : Nat) (b : Nat → Nat) (i : Nat) := b (M+i+1)
def suffixVal (M k : Nat) (b : Nat → Nat) (i : Nat) :=
  PowerWindow.code (afterM M b) (k-i)

theorem physical {M k lo hi : Nat} {x b : Nat → Nat}
    (hp : M = 2^(k+1)) (hk : 25 ≤ k) (large : 26 ≤ M)
    (p : PowerWindow.Path M k (fun i => x (M+i)) (afterM M b))
    (bc : ∀ j, M-25 ≤ j → j ≤ M → b j ≤ 1)
    (st : ∀ j, M-25 ≤ j → j ≤ M → 2*x (j-1) = x j + j*b j)
    (le : clean lo hi (left M b) 0 25 start)
    (ri : clean lo hi (right M k b) 0 25 start) :
    search lo hi 25 0 0 start start = true := by
  let a := fun i => x (M-1-i)
  have link : Pair M 25 a (suffixVal M k b) (left M b) (right M k b) := by
    constructor
    · intro i hi'
      apply bc <;> omega
    · intro i hi'
      exact p.bit (k-1-i) (by omega)
    · intro i hi'
      have e := st (M-1-i) (by omega) (by omega)
      rw [show M-1-i-1=M-1-(i+1) by omega] at e
      have add : (M-1-i)*(b (M-1-i))+(i+1)*(b (M-1-i)) = M*(b (M-1-i)) := by
        rw [← Nat.add_mul, show M-1-i+(i+1) = M by omega]
      unfold a left
      omega
    · intro i hi'
      unfold suffixVal right
      rw [show k-i=k-1-i+1 by omega, PowerWindow.code, show k-(i+1)=k-1-i by omega]
      rfl
  obtain ⟨q,hq⟩ : 2^25 ∣ 2^k := Nat.pow_dvd_pow 2 hk
  have hm : 2^25 ∣ M := by rw [hp]; exact Nat.pow_dvd_pow 2 (by omega)
  refine trace link 25 0 0 start start (by omega) hm ?_ le ri
  have c := (PowerWindow.readout hp (Nat.le_refl k) p).1
  simp only [Nat.add_zero] at c
  have u := st M (by omega) (by omega)
  have w : M*b M=2*(2^25*(q*b M)) := by
    rw [hp,Nat.pow_succ, Nat.mul_comm (2^k),hq, Nat.mul_assoc,
        Nat.mul_assoc (2^25)]
  refine ⟨q*b M,?_⟩
  simp only [a,suffixVal,Nat.sub_zero,Nat.add_zero]
  omega

theorem forbid {M k lo hi : Nat} {x b : Nat → Nat}
    (hp : M = 2^(k+1)) (hk : 25 ≤ k) (large : 26 ≤ M)
    (p : PowerWindow.Path M k (fun i => x (M+i)) (afterM M b))
    (bc : ∀ j, M-25 ≤ j → j ≤ M → b j ≤ 1)
    (st : ∀ j, M-25 ≤ j → j ≤ M → 2*x (j-1) = x j + j*b j)
    (case : (lo=4 ∧ hi=4) ∨ (lo=3 ∧ hi=5) ∨ (lo=5 ∧ hi=3)) :
    ¬(clean lo hi (left M b) 0 25 start ∧ clean lo hi (right M k b) 0 25 start) := by
  rintro ⟨le,ri⟩
  have yes := physical hp hk large p bc st le ri
  have no : search lo hi 25 0 0 start start = false := by
    rcases case with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact empty44
    · exact empty35
    · exact empty53
  rw [no] at yes
  contradiction

#print axioms physical
#print axioms forbid
end Seam
