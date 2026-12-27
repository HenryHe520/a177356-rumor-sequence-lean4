import Std

/- A prescribed word can have no odd-integer change of its weighted sum.
   D stores possible competing differences at the current layer, with
   differences that cannot return to zero discarded. -/
namespace OddDifference

def jump (n : Int) (b : Bool) : Int := if b then n else -n

def push (n : Int) (b : Bool) (D : List Int) : List Int :=
  (((D.map (fun x => 2*x)) ++ (D.map (fun x => 2*x+jump n b))).filter
    (fun z => decide (-n-1 ≤ z ∧ z ≤ n+1))).eraseDups

def run : Int → List Int → List Bool → List Int
  | _,D,[] => D
  | m,D,b::w => run (m+1) (push (m+1) b D) w

theorem push_mem (m x : Int) (q : Bool) (D : List Int) :
    x ∈ push m q D ↔
    (-m-1 ≤ x ∧ x ≤ m+1) ∧ ∃ y ∈ D, x = 2*y ∨ x = 2*y+jump m q := by
  simp only [push,List.mem_eraseDups,List.mem_filter,List.mem_append,
    List.mem_map,decide_eq_true_eq]
  grind

theorem run_append (m : Int) (D : List Int) (u v : List Bool) :
    run m D (u++v) = run (m+u.length) (run m D u) v := by
  induction u generalizing m D with
  | nil => simp [run]
  | cons b u ih =>
    simp only [List.cons_append, run, List.length_cons]
    rw [ih,show m+1+↑u.length=m+↑(u.length+1) by omega]

theorem run_sub {m : Int} {D E : List Int} (h : D ⊆ E) (w : List Bool) :
    run m D w ⊆ run m E w := by
  induction w generalizing m D E with
  | nil => exact h
  | cons b w ih =>
    simp only [run]
    apply ih
    intro z hz
    rw [push_mem] at hz ⊢
    obtain ⟨a,x,hx,bx⟩ := hz
    exact ⟨a,x,h hx,bx⟩

theorem run_neg {m : Int} {D E : List Int} (h : ∀ z ∈ D, -z ∈ E) (w : List Bool) :
    ∀ z ∈ run m D (w.map Bool.not), -z ∈ run m E w := by
  induction w generalizing m D E with
  | nil => exact h
  | cons b w ih =>
    simp only [List.map_cons,run]
    apply ih
    intro z hz
    rw [push_mem] at hz ⊢
    obtain ⟨a,x,hx,eq⟩ := hz
    refine ⟨by omega,-x,h x hx,?_⟩
    cases b <;> simp [jump] at eq ⊢ <;> omega

def Can (m : Int) (D : List Int) (k : Nat) : Prop :=
  ∃ w : List Bool, k ≤ w.length ∧ 0 ∉ run m D w

theorem prepend {m : Int} {D E : List Int} {k : Nat}
    (u : List Bool) (h : run m D u ⊆ E)
    (hc : Can (m+u.length) E (k-u.length)) : Can m D k := by
  obtain ⟨w,hw,hz⟩ := hc
  refine ⟨u++w,by rw [List.length_append]; omega,?_⟩
  rw [run_append]
  exact fun h0 => hz (run_sub h w h0)

theorem swap_pair {m a b : Int} {k : Nat}
    (h : Can m [-b,a] k) : Can m [-a,b] k := by
  obtain ⟨w,hw,hz⟩ := h
  refine ⟨w.map Bool.not,by simpa,?_⟩
  intro h0
  have hf : ∀ z ∈ [-a,b], -z ∈ [-b,a] := by simp
  apply hz
  simpa using run_neg hf w 0 h0

theorem far {m a b : Int} (ha : 0 < a) (hs : a+b=m) (hg : a+3 ≤ b) :
    run m [-a,b] [true] ⊆ [-(2*a),m+1-2*a] := by
  intro z hz
  simp only [run,push_mem,List.mem_cons,List.not_mem_nil,or_false,jump,
    ↓reduceIte] at hz ⊢
  obtain ⟨_,x,hx,h⟩ := hz
  omega

theorem close {m a b : Int} (hm : 18 ≤ m) (hs : a+b=m)
    (ho : a ≤ b) (hg : b ≤ a+2) :
    run m [-a,b] [true,true,false] ⊆ [-(m+3-4*(b-a+1)),4*(b-a+1)] := by
  intro z hz
  simp only [run,push_mem,List.mem_cons,List.not_mem_nil,or_false,jump,
    Bool.false_eq_true,↓reduceIte] at hz ⊢
  obtain ⟨_,p,⟨_,q,⟨_,x,hx,h⟩,hq⟩,hp⟩ := hz
  omega

theorem escape (k : Nat) (m a b : Int) (hm : 18 ≤ m)
    (ha : 0 < a) (hb : 0 < b) (hs : a+b=m) : Can m [-a,b] k := by
  induction k using Nat.strongRecOn generalizing m a b with
  | ind k ih =>
    by_cases hk : k=0
    · exact ⟨[],by simp [hk],by simp [run]; omega⟩
    have ordered (a b : Int) (ha : 0<a) (hs : a+b=m) (hab : a≤b) :
        Can m [-a,b] k := by
      by_cases h : a+3 ≤ b
      · apply prepend [true] (far ha hs h)
        simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
        exact ih (k-1) (by omega) _ (2*a) _ (by omega) (by omega) (by omega) (by omega)
      · apply prepend [true,true,false] (close hm hs hab (by omega))
        simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
        exact ih (k-3) (by omega) _ (m+3-4*(b-a+1)) _ (by omega) (by omega) (by omega) (by omega)
    by_cases ho : a ≤ b
    · exact ordered a b ha hs ho
    · exact swap_pair (ordered b a hb (by omega) (by omega))

def D8 : List Int := [-9,-7,-5,-3,-1,1,3,5,7,9]
def start8 : List Bool :=
  [true,false,true,true,false,true,true,true,false,false,true,true,true,true,
   false,false,false,true,true,false,true,false,true,false,false]

theorem seed8 : run 8 D8 start8 ⊆ [-17,16] := by decide

theorem no_uniform_pair_8 (k : Nat) : Can 8 D8 k := by
  apply prepend start8 seed8
  exact escape _ 33 17 16 (by decide) (by decide) (by decide) (by decide)

def cost (n : Int) (b : Bool) : Int := if b then n else 0
def total : Int → List Bool → Int
  | _, [] => 0
  | m, b::w => cost (m+1) b * 2^w.length + total (m+1) w

theorem zero_stays {m : Int} {D : List Int} (hm : 0 ≤ m) (h : 0 ∈ D)
    (w : List Bool) : 0 ∈ run m D w := by
  induction w generalizing m D with
  | nil => exact h
  | cons b w ih =>
    apply ih (by omega : 0 ≤ m+1)
    rw [push_mem]
    exact ⟨by omega,0,h,Or.inl (by decide)⟩

theorem back {m d : Int} (hm : 0 ≤ m) (w u : List Bool) (hl : w.length=u.length)
    (eq : d * 2^w.length + total m w - total m u = 0) :
    (-m-1 ≤ d ∧ d ≤ m+1) ∧ ∀ D : List Int, d ∈ D → 0 ∈ run m D w := by
  induction w generalizing m d u with
  | nil =>
    cases u with
    | nil =>
      simp [total] at eq
      subst d
      exact ⟨by omega,fun _ h => h⟩
    | cons => simp at hl
  | cons b w ih =>
    cases u with
    | nil => simp at hl
    | cons c u =>
      simp only [List.length_cons,Nat.succ.injEq] at hl
      simp only [List.length_cons,total,← hl,Int.pow_succ] at eq
      let e := 2*d + cost (m+1) b - cost (m+1) c
      have ee : e * 2^w.length + total (m+1) w - total (m+1) u = 0 := by
        unfold e
        rw [Int.sub_mul,Int.add_mul,Int.mul_assoc]
        rw [Int.mul_comm d (2^w.length * 2),Int.mul_right_comm,Int.mul_comm (2^w.length) d] at eq
        omega
      obtain ⟨hbound,go⟩ := ih (by omega) u hl ee
      have alt : e=2*d ∨ e=2*d+jump (m+1) b := by
        cases b <;> cases c <;> simp [e,cost,jump] <;> omega
      constructor
      · cases b <;> simp [jump] at alt <;> omega
      · intro D hd
        apply go
        rw [push_mem]
        exact ⟨hbound,d,hd,alt⟩

theorem unpaired_word_8 (k : Nat) :
    ∃ w : List Bool, w.length = k ∧
      ∀ u : List Bool, u.length=k → ∀ d : Int, d%2=1 →
        d * 2^k + total 8 w - total 8 u ≠ 0 := by
  obtain ⟨v,hv,hn⟩ := no_uniform_pair_8 k
  have ht : (v.take k).length=k := by simp [Nat.min_eq_left hv]
  refine ⟨v.take k,ht,?_⟩
  intro u hu d hd eq
  obtain ⟨bd,h⟩ := back (d := d) (by decide : (0:Int)≤8) (v.take k) u
    (ht.trans hu.symm) (by rw [ht]; exact eq)
  have hi : d ∈ D8 := by simp [D8]; omega
  apply hn
  rw [←List.take_append_drop k v,run_append]
  exact zero_stays (by omega) (h D8 hi) _

end OddDifference
#print axioms OddDifference.push_mem
#print axioms OddDifference.run_append
#print axioms OddDifference.run_sub
#print axioms OddDifference.run_neg
#print axioms OddDifference.prepend
#print axioms OddDifference.swap_pair
#print axioms OddDifference.far
#print axioms OddDifference.close
#print axioms OddDifference.escape
#print axioms OddDifference.seed8
#print axioms OddDifference.no_uniform_pair_8
#print axioms OddDifference.zero_stays
#print axioms OddDifference.back
#print axioms OddDifference.unpaired_word_8
