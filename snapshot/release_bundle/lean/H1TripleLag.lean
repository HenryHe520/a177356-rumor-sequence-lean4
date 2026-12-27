import H1MatchBounds

/-! Bound for quotient matches at lag 3 * 2^a. Only integer arithmetic. -/
namespace RumorH1.TripleLag
open RumorH1.Bits RumorH1.Four RumorH1.Dyadic

/-- Nine times the deviation from the reference value for the four
possible scaled differences. The two interior slopes alternate. -/
def err (t x : Nat) (j : Int) : Int :=
  if j = 0 then 9*(x:Int)
  else if j = 1 then 9*(x:Int)-3*(t:Int)-8
  else if j = 2 then 9*(x:Int)-6*(t:Int)-10
  else 9*(x:Int)-9*(t:Int)-18

theorem mapped {t x : Nat} {j : Int} (hx : x ≤ t)
    (hl : 0 ≤ 2*j-3*(bit t x : Int)) (hu : 2*j-3*(bit t x : Int) ≤ 3) :
    0 ≤ j ∧ j ≤ 3 ∧
    err (t+1) (2*x%(t+1)) (2*j-3*(bit t x : Int)) = 2*err t x j := by
  unfold bit at *
  split at hl <;> rename_i h
  · rw [if_pos h] at hu ⊢
    rw [Nat.mod_eq_of_lt h]
    unfold err
    repeat' first | omega | split
  · rw [if_neg h] at hu ⊢
    rw [Nat.mod_eq_sub_mod (by omega : t+1 ≤ 2*x),
      Nat.mod_eq_of_lt (by omega : 2*x-(t+1) < t+1)]
    unfold err
    repeat' first | omega | split

/-- A final index in [0,3] forces all earlier indices into [0,3].
Work backwards to obtain an error bound at the start of the block. -/
theorem middle (m t x : Nat) (j : Int) (hx : x ≤ t)
    (hr : 0 ≤ ((2^m:Nat):Int)*j - 3*(Cw (bits t x m):Int) ∧
      ((2^m:Nat):Int)*j - 3*(Cw (bits t x m):Int) ≤ 3) :
    0 ≤ j ∧ j ≤ 3 ∧
    -(9*((t:Int)+m+2)) ≤ ((2^m:Nat):Int)*err t x j ∧
    ((2^m:Nat):Int)*err t x j ≤ 9*((t:Int)+m+2) := by
  induction m generalizing t x j with
  | zero =>
    simp [bits,Cw] at hr
    simp only [Nat.pow_zero,Int.natCast_one,Int.one_mul,Int.natCast_zero]
    unfold err
    repeat' first | omega | split
  | succ m ih =>
    let j' := 2*j - 3*(bit t x : Int)
    have eq : ((2^(m+1):Nat):Int)*j - 3*(Cw (bits t x (m+1)):Int) =
        ((2^m:Nat):Int)*j' - 3*(Cw (bits (t+1) (2*x%(t+1)) m):Int) := by
      rw [bits,Cw,bits_length,Nat.pow_succ]
      simp only [Int.natCast_add,Int.natCast_mul,show ((2 : Nat) : Int) = 2 by rfl]
      unfold j'
      grind
    rw [eq] at hr
    obtain ⟨hl,hu,h1,h2⟩ := ih (t+1) (2*x%(t+1)) j'
      (Nat.le_of_lt (Nat.mod_lt _ (by omega))) hr
    obtain ⟨l,u,he⟩ := mapped hx hl hu
    change err (t+1) (2*x%(t+1)) j' = 2*err t x j at he
    rw [he] at h1 h2
    rw [Nat.pow_succ, Int.natCast_mul,show ((2 : Nat) : Int) = 2 by rfl,Int.mul_assoc]
    exact ⟨l,u,by omega,by omega⟩

/-- The short final block confines the middle endpoint index. -/
theorem tail_range {T x y d r : Nat} {j : Int}
    (hx : x ≤ T) (hy : y ≤ T+3*d)
    (he : bits T x r = bits (T+3*d) y r)
    (hd : (y:Int)-x = (d:Int)*j) (hdp : 0 < d)
    (hs : T+3*d+r < d*2^r) : 0 ≤ j ∧ j ≤ 3 := by
  let c := Cw (bits T x r)
  have hc : c < 2^r := by
    have h := Cw_lt_pow _ (bits_mem hx r)
    rwa [bits_length] at h
  have hdel := run_diff_affine hx hy he
  rw [hd] at hdel
  have hf : (run (T+3*d) y r : Int) - run T x r =
      (d:Int) * (((2^r:Nat):Int)*j - 3*(c:Int)) := by
    rw [hdel]
    unfold c
    rw [Int.natCast_mul]
    grind
  have lx := run_le_layer hx r
  have ly := run_le_layer hy r
  have dpos : (0:Int) < (d:Int) := by omega
  have hi : ((2^r:Nat):Int)*j - 3*(c:Int) < ((2^r:Nat):Int) := by
    apply (Int.mul_lt_mul_left dpos).mp
    rw [← hf, ← Int.natCast_mul]
    omega
  have lo : -((2^r:Nat):Int) < ((2^r:Nat):Int)*j - 3*(c:Int) := by
    apply (Int.mul_lt_mul_left dpos).mp
    rw [← hf, Int.mul_neg, ← Int.natCast_mul]
    omega
  constructor
  · apply Classical.byContradiction
    intro hn
    have h := Int.mul_le_mul_of_nonneg_left (show j ≤ -1 by omega)
      (show (0:Int) ≤ ((2^r:Nat):Int) by omega)
    simp only [Int.mul_neg, Int.mul_one] at h
    omega
  · apply Classical.byContradiction
    intro hn
    have h := Int.mul_le_mul_of_nonneg_left (show 4 ≤ j by omega)
      (show (0:Int) ≤ ((2^r:Nat):Int) by omega)
    omega

theorem after_prefix {T x y d r m : Nat} {j : Int}
    (hx : x ≤ T) (hy : y ≤ T+3*d) (hp : 0 < x)
    (he : bits T x (m+r) = bits (T+3*d) y (m+r))
    (hd : (y:Int)-x = (d:Int)*j) (hdp : 0 < d)
    (hs : T+3*d+m+r < d*2^r) (hb : 9*(T+m+2) < 2^m) : False := by
  have hem := bits_prefix_eq (show m ≤ m+r by omega) he
  have hdel := run_diff_affine hx hy hem
  rw [hd,Int.natCast_mul] at hdel
  let J := ((2^m:Nat):Int)*j - 3*(Cw (bits T x m):Int)
  have hDM : (run (T+3*d) y m : Int) - run T x m = (d:Int)*J := by
    rw [hdel]
    unfold J
    grind
  have hsuf : bits (T+m) (run T x m) r =
      bits (T+m+3*d) (run (T+3*d) y m) r := by
    rw [show T+m+3*d = T+3*d+m by omega,bits_suffix,bits_suffix,he]
  have rangeJ := tail_range (run_le_layer hx m)
    (show run (T+3*d) y m ≤ T+m+3*d by have := run_le_layer hy m; omega)
    hsuf hDM hdp (by omega)
  obtain ⟨l,u,hlo,hhi⟩ := middle m T x j hx rangeJ
  have hn : err T x j ≠ 0 := by
    unfold err
    repeat' first | omega | split
  rcases (show err T x j ≤ -1 ∨ 1 ≤ err T x j by omega) with h | h
  · have hneg := Int.mul_le_mul_of_nonneg_left h
      (show (0:Int) ≤ ((2^m:Nat):Int) by omega)
    simp only [Int.mul_neg,Int.mul_one] at hneg
    omega
  · have hpos := Int.mul_le_mul_of_nonneg_left h
      (show (0:Int) ≤ ((2^m:Nat):Int) by omega)
    simp only [Int.mul_one] at hpos
    omega

/-- Two legal states, starting 3 * 2^a layers apart. -/
theorem no_long_match {u x y a h : Nat} (hx : x ≤ u)
    (hy : y ≤ u+3*2^a) (hp : 0 < run u x a)
    (size : u+3*2^a+(2*h+4)+1 < 2^h) :
    bits u x (2*h+4) ≠ bits (u+3*2^a) y (2*h+4) := by
  intro e
  have ha : a < h := by
    apply Classical.byContradiction
    intro hn
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show h ≤ a by omega)
    omega
  let j := (y:Int)-x-3*(Cw (bits u x a):Int)
  have eqA := bits_prefix_eq (show a ≤ 2*h+4 by omega) e
  have hd : (run (u+3*2^a) y a : Int) - run u x a = ((2^a:Nat):Int)*j := by
    rw [run_diff_affine hx hy eqA,Int.natCast_mul]
    unfold j
    grind
  have suf : bits (u+a) (run u x a) ((h+4)+(h-a)) =
      bits (u+a+3*2^a) (run (u+3*2^a) y a) ((h+4)+(h-a)) := by
    rw [show u+a+3*2^a=u+3*2^a+a by omega, bits_suffix, bits_suffix,
        show a+(h+4+(h-a))=2*h+4 by omega,e]
  have ht : 2^a*2^(h-a)=2^h := by rw [← Nat.pow_add,show a+(h-a)=h by omega]
  have hv : 2^(h+4)=2^h*16 := by rw [Nat.pow_add]
  exact after_prefix (run_le_layer hx a)
    (show run (u+3*2^a) y a ≤ u+a+3*2^a by have := run_le_layer hy a; omega)
    hp suf hd (Nat.pow_pos (by decide)) (by omega) (by omega)

/-- Matching length on a single orbit at lag three times a power of two. -/
theorem same_orbit_b3 {u x a h L : Nat} (hx : x ≤ u)
    (hp : 0 < run u x (3*2^a))
    (e : bits u x L = bits (u+3*2^a) (run u x (3*2^a)) L)
    (size : u+3*2^a+L+1 < 2^h) : L ≤ 2*h+3 := by
  have hpos : 0 < run u x a := by
    have := RumorH1.MatchBounds.le_two_pow a
    apply Classical.byContradiction
    intro hn
    rw [show 3*2^a=a+(3*2^a-a) by omega,run_add,
      show run u x a = 0 by omega,run_zero] at hp
    omega
  apply Classical.byContradiction
  intro hn
  exact no_long_match (a:=a) (h:=h) hx (run_le_layer hx _) hpos
    (by omega) (bits_prefix_eq (by omega) e)

end RumorH1.TripleLag
