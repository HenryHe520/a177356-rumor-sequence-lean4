import Std

/- The word at M+i is compared with the word at M+k+i, M=2^k.
   A path starts at S=M-L. b i is the digit entering layer S+i+1. -/
namespace DirectedSeam

structure Path (S : Nat) (x b : Nat → Nat) : Prop where
  inside : ∀ i, 0 < x i ∧ x i ≤ S+i+1
  bit : ∀ i, b i ≤ 1
  step : ∀ i, 2*x i = x (i+1)+(S+i+1)*b i

def readBits (b : Nat → Nat) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2 * readBits b i n + b (i+n)

variable {S L k : Nat} {x b : Nat → Nat}

theorem shift (b : Nat → Nat) (i k : Nat) :
    2*readBits b i k + b (i+k) =
      readBits b (i+1) k + 2^k*b i := by
  induction k with
  | zero => simp [readBits]
  | succ k ih =>
    rw [readBits, readBits, Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc,
        show i+1+k = i+(k+1) by omega]
    omega

def inv (x : Nat → Nat) (S : Nat) (i : Nat) := S+i+2-x i
def flip (b : Nat → Nat) (i : Nat) := 1-b i

theorem mirror (p : Path S x b) : Path S (inv x S) (flip b) := by
  constructor
  · intro i
    have hi := p.inside i
    unfold inv
    omega
  · intro i
    unfold flip
    omega
  · intro i
    have hi := p.inside i
    have hj := p.inside (i+1)
    have he := p.step i
    have hb := p.bit i
    unfold inv flip
    rcases (show b i = 0 ∨ b i = 1 by omega) with h|h <;>
      rw [h] at he ⊢ <;> simp at he ⊢ <;> omega

theorem sumWords (p : Path S x b) (i j : Nat) :
    readBits b i j + readBits (flip b) i j + 1 = 2^j := by
  induction j with
  | zero => simp [readBits]
  | succ j ih =>
    have h := p.bit (i+j)
    rw [readBits, readBits, Nat.pow_succ]
    unfold flip at *
    omega

theorem lower (p : Path S x b) (i M : Nat) (hi : M ≤ S+i+1) (j : Nat) :
    M * readBits b i j + x (i+j) ≤ 2^j * x i := by
  induction j with
  | zero => simp [readBits]
  | succ j ih =>
    have he := p.step (i+j)
    have ht := Nat.mul_le_mul_right (b (i+j))
      (show M ≤ S+(i+j)+1 by omega)
    rw [readBits, Nat.mul_add, Nat.mul_left_comm M 2, Nat.pow_succ,
        Nat.mul_comm (2^j), Nat.mul_assoc, ← Nat.add_assoc]
    omega

theorem positive (p : Path S x b) (i k : Nat) (hi : 2^k ≤ S+i+1) :
    readBits b i k < x i := by
  have h := lower p i (2^k) hi k
  have h' := p.inside (i+k)
  by_cases a : x i ≤ readBits b i k
  · have hw := Nat.mul_le_mul_left (2^k) a
    omega
  · omega

/- e is the shifted integer E+L-2. The interval endpoints are i and L-1. -/
def rangeOK (L i e : Nat) : Prop :=
    min i (L-1) ≤ e ∧ e ≤ max i (L-1)

def carry (k L : Nat) (x b : Nat → Nat) (i e : Nat) : Prop :=
    x i + L = readBits b i k + e + 2

theorem nextEq (p : Path S x b) (hp : S+L=2^k) (i : Nat) :
    2*x i + L*b i + readBits b (i+1) k =
      x (i+1) + (i+1)*b i + 2*readBits b i k + b (i+k) := by
  have he := p.step i
  have hs := shift b i k
  rw [← hp,Nat.add_mul] at hs
  rw [Nat.add_assoc S i 1,Nat.add_mul] at he
  omega

theorem bounded (p : Path S x b) (hp : S+L=2^k) (hl : 2 ≤ L) (i : Nat) :
    ∃ e, carry k L x b i e ∧ rangeOK L i e := by
  suffices h : ∀ n j, L ≤ j+1+n → ∃ e, carry k L x b j e ∧ rangeOK L j e by
    exact h L i (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    have hj' : 2^k ≤ S+j+1 := by omega
    have a := positive p j k hj'
    have b' := positive (mirror p) j k hj'
    have c := sumWords p j k
    unfold inv at b'
    refine ⟨x j + L - (readBits b j k + 2), ?_, ?_⟩
    · unfold carry
      omega
    · unfold rangeOK
      omega
  | succ n ih =>
    intro j hj
    by_cases h : L ≤ j+1
    · exact ih j (by omega)
    obtain ⟨e,hc,hr⟩ := ih (j+1) (by omega)
    have hn := nextEq p hp j
    have hu := p.bit j
    have hv := p.bit (j+k)
    unfold carry at hc
    unfold rangeOK at hr
    refine ⟨x j + L - (readBits b j k + 2), ?_, ?_⟩ <;>
      (first | unfold carry | unfold rangeOK) <;>
      rcases (show b j = 0 ∨ b j = 1 by omega) with hj0|hj1
    all_goals first | rw [hj0] at hn | rw [hj1] at hn
    all_goals simp only [Nat.mul_zero,Nat.mul_one] at hn
    all_goals omega

/- A filter sees the number of digits and the integer read so far.
   Rechecking suffixes at each step tests every substring. -/
abbrev Filter := Nat → Nat → Bool

def fits (ok : Filter) (u : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | n+1, i, a => ok (i+1) (2*a+u i) = true ∧ fits ok u n (i+1) (2*a+u i)

def test (ok : Filter) (L : Nat) : Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => true
  | n+1, i, e, a, d =>
    let child := fun (u v : Nat) =>
      let left := 2*e+2+L*u
      let right := L+(i+1)*u+v
      let f := left-right
      let A := 2*a+u
      let D := 2*d+v
      decide (right ≤ left) && decide (min (i+1) (L-1) ≤ f) &&
        decide (f ≤ max (i+1) (L-1)) && ok (i+1) A && ok (i+1) D &&
        test ok L n (i+1) f A D
    child 0 0 || child 0 1 || child 1 0 || child 1 1

def check (ok : Filter) (L n : Nat) : Bool :=
  (List.range L).any (fun e => test ok L n 0 e 0 0)

def far (b : Nat → Nat) (k i : Nat) := b (i+k)

theorem trace (p : Path S x b) (hp : S+L=2^k) (hl : 2 ≤ L)
    (ok : Filter) (n i e a d : Nat) (he : carry k L x b i e)
    (ha : fits ok b n i a) (hd : fits ok (far b k) n i d) :
    test ok L n i e a d = true := by
  induction n generalizing i e a d with
  | zero => rfl
  | succ n ih =>
    obtain ⟨f, hf, hr⟩ := bounded p hp hl (i+1)
    have hn := nextEq p hp i
    have hb := p.bit i
    have hv := p.bit (i+k)
    rw [fits] at ha hd
    unfold far at hd
    have ht := ih (i+1) f (2*a+b i) (2*d+b (i+k)) hf ha.2 hd.2
    unfold carry at he hf
    have eq : 2*e+2+L*b i = L+(i+1)*b i+b (i+k)+f := by omega
    have one : ∀ u v : Nat, u = b i → v = b (i+k) →
        (decide (L+(i+1)*u+v ≤ 2*e+2+L*u) &&
        decide (min (i+1) (L-1) ≤ 2*e+2+L*u-(L+(i+1)*u+v)) &&
        decide (2*e+2+L*u-(L+(i+1)*u+v) ≤ max (i+1) (L-1)) &&
        ok (i+1) (2*a+u) && ok (i+1) (2*d+v) &&
        test ok L n (i+1) (2*e+2+L*u-(L+(i+1)*u+v)) (2*a+u) (2*d+v)) = true := by
      intro u v hu hval
      rw [hu,hval,eq,Nat.add_sub_cancel_left,ha.1,hd.1,ht]
      simp [hr.1,hr.2]
    rw [test]
    rcases (show 0 = b i ∨ 1 = b i by omega) with h0|h1 <;>
      rcases (show 0 = b (i+k) ∨ 1 = b (i+k) by omega) with g0|g1
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl
        (Bool.or_eq_true_iff.mpr (.inl (one 0 0 h0 g0))))))
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl
        (Bool.or_eq_true_iff.mpr (.inr (one 0 1 h0 g1))))))
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (one 1 0 h1 g0))))
    · exact Bool.or_eq_true_iff.mpr (.inr (one 1 1 h1 g1))

theorem reject (p : Path S x b) (hp : S+L=2^k) (hl : 2 ≤ L)
    {ok : Filter} {n : Nat} (empty : check ok L n = false)
    (ha : fits ok b n 0 0) (hd : fits ok (far b k) n 0 0) : False := by
  obtain ⟨e,he,hr⟩ := bounded p hp hl 0
  have hj := trace p hp hl ok n 0 e 0 0 he ha hd
  have hey : check ok L n = true := by
    apply List.any_eq_true.mpr
    unfold rangeOK at hr
    exact ⟨e,List.mem_range.mpr (by omega),hj⟩
  rw [empty] at hey
  contradiction

/- Test all suffixes by their binary integer, compared with a prefix of the bound. -/
def lexAux (a : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | t+1, c => decide (c ≤ a % (2^(t+1))) && lexAux a t (c/2)

def lexFilter (h c : Nat) : Filter := fun n a =>
  lexAux a (min n h) (c / 2^(h-min n h))

def isoFilter (c : Nat) : Filter := fun n a =>
  (decide (n < 3) || (a % 8 != 2 && a % 8 != 5)) &&
  (decide (n < 4) || a % 16 != c)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem lexSmall : check (lexFilter 10 367) 2 21 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem lexFull : check (lexFilter 29 192411579) 2 37 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem isoZero : check (isoFilter 0) 7 19 = false := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 20000 in
theorem isoOne : check (isoFilter 15) 7 19 = false := by decide +kernel

theorem physicalLex (p : Path S x b) (hp : S+2=2^k)
    (ha : fits (lexFilter 29 192411579) b 37 0 0)
    (hd : fits (lexFilter 29 192411579) (far b k) 37 0 0) : False :=
  reject p hp (by decide) lexFull ha hd

theorem physicalZero (p : Path S x b) (hp : S+7=2^k)
    (ha : fits (isoFilter 0) b 19 0 0) (hd : fits (isoFilter 0) (far b k) 19 0 0) : False :=
  reject p hp (by decide) isoZero ha hd

theorem physicalOne (p : Path S x b) (hp : S+7=2^k)
    (ha : fits (isoFilter 15) b 19 0 0) (hd : fits (isoFilter 15) (far b k) 19 0 0) : False :=
  reject p hp (by decide) isoOne ha hd

#print axioms bounded
#print axioms trace
#print axioms lexSmall
#print axioms lexFull
#print axioms isoZero
#print axioms isoOne
#print axioms physicalLex
#print axioms physicalZero
#print axioms physicalOne
end DirectedSeam

namespace DirectedSeam

variable {S k : Nat} {x b : Nat → Nat}

theorem upperDigit (p : Path S x b) (i j : Nat) :
    2^j*x i < (S+i)*(readBits b i j + 1) + 2^j*2 := by
  have h := lower (mirror p) i (S+i) (by omega) j
  have u := (mirror p).inside (i+j)
  have v := p.inside i
  have w := congrArg (fun a => (S+i)*a) (sumWords p i j)
  change (S+i)*(readBits b i j + readBits (flip b) i j + 1) = (S+i)*2^j at w
  rw [Nat.mul_add,Nat.mul_add, Nat.mul_one, Nat.mul_comm (S+i) (2^j)] at w
  unfold inv at h u
  rw [Nat.mul_sub, Nat.mul_add (2^j) (S+i)] at h
  have e := Nat.mul_le_mul_left (2^j) (show x i ≤ S+i+2 by omega)
  rw [Nat.mul_add (2^j) (S+i)] at e
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem cut (p : Path S x b) (i h c j : Nat) (hj : j ≤ h)
    (hbig : c*(S+i)+2^h*2 ≤ 2^h*x i) :
    c / 2^(h-j) ≤ readBits b i j := by
  by_cases ht : readBits b i j + 1 ≤ c / 2^(h-j)
  · have hn := (Nat.le_div_iff_mul_le (by exact Nat.pow_pos (by decide))).mp ht
    have hu := Nat.mul_lt_mul_of_pos_right (upperDigit p i j) (show 0 < 2^(h-j) by exact Nat.pow_pos (by decide))
    have he := Nat.mul_le_mul_left (S+i) hn
    have pow : 2^j*2^(h-j) = 2^h := by rw [← Nat.pow_add]; congr 1; omega
    rw [Nat.mul_right_comm (2^j) (x i),pow,Nat.add_mul,
        Nat.mul_assoc (S+i),Nat.mul_right_comm (2^j) 2,pow] at hu
    rw [Nat.mul_comm c (S+i)] at hbig
    omega
  · omega

theorem splitWord (b : Nat → Nat) (i a t : Nat) :
    readBits b i (a+t) = readBits b (i+a) t + 2^t * readBits b i a := by
  induction t with
  | zero => simp [readBits]
  | succ t ih =>
    rw [← Nat.add_assoc,readBits,ih,readBits,Nat.pow_succ,Nat.mul_comm (2^t) 2,
        Nat.mul_assoc 2 (2^t),show i+(a+t) = i+a+t by omega]
    omega

theorem tailWord (p : Path S x b) (u : Nat → Nat) (d n t : Nat)
    (eq : ∀ l, u l = b (l+d)) (ht : t ≤ n) :
    readBits u 0 n % 2^t = readBits b (n-t+d) t := by
  have h : ∀ i s, readBits u i s = readBits b (i+d) s := by
    intro i s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [readBits,readBits,ih,eq,show i+s+d=i+d+s by omega]
  have h1 := splitWord u 0 (n-t) t
  rw [Nat.sub_add_cancel ht,Nat.zero_add,h (n-t) t] at h1
  rw [h1,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by have := sumWords p (n-t+d) t; omega)

theorem allSuffix (p : Path S x b) (u : Nat → Nat) (d n h c : Nat)
    (eq : ∀ l, u l = b (l+d))
    (big : ∀ i < n, c*(S+(i+d))+2^h*2 ≤ 2^h*x (i+d))
    (t : Nat) (hn : t ≤ n) (hh : t ≤ h) :
    lexAux (readBits u 0 n) t (c/2^(h-t)) = true := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lexAux,Bool.and_eq_true]
    constructor
    · apply decide_eq_true
      rw [tailWord p u d n (t+1) eq hn]
      exact cut p (n-(t+1)+d) h c (t+1) hh (big _ (by omega))
    · rw [Nat.div_div_eq_div_mul,← Nat.pow_succ,show (h-(t+1)).succ = h-t by omega]
      exact ih (by omega) (by omega)

theorem fitsBig (p : Path S x b) (u : Nat → Nat) (d h c : Nat)
    (eq : ∀ l, u l = b (l+d)) (n i : Nat)
    (big : ∀ a < i+n, c*(S+(a+d))+2^h*2 ≤ 2^h*x (a+d)) :
    fits (lexFilter h c) u n i (readBits u 0 i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    rw [fits, show 2*readBits u 0 i + u i = readBits u 0 (i+1) by simp [readBits]]
    constructor
    · exact allSuffix p u d (i+1) h c eq (fun a ha => big a (by omega))
        _ (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    · exact ih (i+1) (fun a ha => big a (by omega))

def low (S : Nat) (x : Nat → Nat) (i : Nat) : Prop :=
    2^29*x i < 192411579*(S+i)+2^29*2

theorem directed (p : Path S x b) (hp : S+2=2^k) :
    ∃ i < 37, low S x i ∨ low S x (i+k) := by
  apply Classical.byContradiction
  intro na
  apply physicalLex p hp
  · apply fitsBig p b 0 _ _ (by simp) 37 0
    intro i hi
    simp only [Nat.add_zero]
    exact Nat.le_of_not_gt (fun h => na ⟨i,by omega,.inl h⟩)
  · apply fitsBig p (far b k) k _ _ (fun _ => rfl) 37 0
    intro i hi
    exact Nat.le_of_not_gt (fun h => na ⟨i,by omega,.inr h⟩)

theorem both (p : Path S x b) (hp : S+2=2^k) :
    (∃ i < 37, low S x i ∨ low S x (i+k)) ∧
    (∃ i < 37, low S (inv x S) i ∨ low S (inv x S) (i+k)) :=
  ⟨directed p hp,directed (mirror p) hp⟩

#print axioms both
end DirectedSeam
