import H1Gate

namespace PairDebt

/-- With enough space below the upper boundary, formal backwards bits suffice. -/
theorem gate_lift (n h m g u v y : Nat)
    (hm : n+h=m+2^h*u) (ht : h≤m)
    (eg : y+(g+2^h*v)=n+h+2) (hb : y+3*2^h≤n+h+2)
    (hg : gate h m g true=true) : Has n h y := by
  induction h generalizing m g u v y with
  | zero =>
    simp at hb
    exact ⟨y,by omega,rfl⟩
  | succ h ih =>
    simp only [Nat.pow_succ,Nat.mul_right_comm (2^h) 2] at hm eg
    rw [Nat.pow_succ,←Nat.mul_assoc] at hb
    have := Nat.two_pow_pos h
    have he : n+h=(m-1)+2^h*(u*2) := by rw [← Nat.mul_assoc]; omega
    simp only [gate,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,true_or] at hg
    apply has_step (by omega)
    rcases hg with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · right
      exact ⟨by omega, ih _ _ _ v _ he (by omega) (by omega) (by omega) h2⟩
    · left
      refine ⟨by omega, ih _ _ _ (u+v) _ he (by omega) ?_ (by omega) h2⟩
      rw [Nat.mul_add]
      omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem rich_table : ∀ i : Fin 128, i.val%4≤1 →
    gate 7 117 i.val true=true ∨ gate 7 117 (i.val+127) true=true ∨
    gate 7 117 (i.val+123) true=true ∨ gate 7 117 (i.val+250) true=true := by
  decide +kernel

theorem rich_seven {n b z : Nat} (hn : n%128=110) (hb : b%128=127)
    (hz : z%4≤1) (hs : z+(4*b-1)+b+384≤n+9) :
    ∃ y, Box b z y ∧ Has n 7 y := by
  let g := n+9-(z+(4*b-1)+b)
  let i : Fin 128 := ⟨g%128, by omega⟩
  have hi : i.val=g%128 := rfl
  have hg : g+ (z+(4*b-1)+b)=n+9 := by unfold g; omega
  have hp : i.val%4≤1 := by omega
  have he : n+7=117+2^7*(n/128) := by omega
  rcases rich_table i hp with h|h|h|h
  · refine ⟨_,.inr (.inr (.inr rfl)),gate_lift _ _ _ _ _ (g/128) _ he (by decide) ?_ ?_ h⟩ <;> omega
  · refine ⟨_,.inr (.inr (.inl rfl)),gate_lift _ _ _ _ _ (g/128+b/128) _ he (by decide) ?_ ?_ h⟩ <;> omega
  · refine ⟨_,.inr (.inl rfl),gate_lift _ _ _ _ _ (g/128+(4*b-1)/128) _ he (by decide) ?_ ?_ h⟩ <;> omega
  · refine ⟨_,.inl rfl,gate_lift _ _ _ _ _ (g/128+(4*b-1)/128+b/128) _ he (by decide) ?_ ?_ h⟩ <;> omega

theorem double_seven {n b x q r : Nat} (hn : n%128=110) (hb : b%128=127)
    (hq : q%4=2) (hs : x+q+(4*b-1)+b+384≤n+9)
    (hj : ∀ y, Box b x y ∨ Box b (x+q) y → run (n+7) y 11=r) :
    ∃ v, v<n ∧ ∀ k, run n v (18+k)=run (n+18) r k := by
  have ex : ∃ y, (Box b x y ∨ Box b (x+q) y) ∧ Has n 7 y := by
    by_cases h : x%4≤1
    · obtain ⟨y,hy,p⟩ := rich_seven hn hb h (by omega)
      exact ⟨y,.inl hy,p⟩
    · obtain ⟨y,hy,p⟩ := rich_seven (z:=x+q) hn hb (by omega) hs
      exact ⟨y,.inr hy,p⟩
  obtain ⟨y,hy,v,hv,p⟩ := ex
  refine ⟨v,hv,fun k => ?_⟩
  have e : run n v 18=r := by
    rw [show 18=7+11 by decide,compose,p,hj y hy]
  rw [compose,e]

theorem quiet_death {m x j : Nat} (hx : 2≤x) (hj : 0<j)
    (he : 2^j*x=m+j) : run m x j=0 ∧ ∀ i, i<j → 0<run m x i := by
  induction j generalizing m x with
  | zero => omega
  | succ j ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at he
    cases j with
    | zero =>
      simp at he
      refine ⟨by rw [run,run,he,Nat.mod_self],?_⟩
      intro i hi
      rw [show i=0 by omega,run]
      omega
    | succ j =>
      have hl := growing_gap (j+1) (2*x) (by omega)
      have hs : 2*x%(m+1)=2*x := Nat.mod_eq_of_lt (by omega)
      obtain ⟨h,p⟩ := ih (m:=m+1) (x:=2*x) (by omega) (by omega) (by omega)
      refine ⟨by rw [restart,hs,h],?_⟩
      intro i hi
      cases i with
      | zero => rw [run];omega
      | succ i => rw [restart,hs];exact p i (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem short_table : ∀ i : Fin 31, (i.val+1)%2=0 →
    gate (min 34 (11+i.val)) (249856+i.val) ((249857+i.val)/2+1) true=false := by
  decide +kernel

/-- A positive trajectory cannot make its last step to zero at M+1,...,M+31. -/
theorem no_last {t x k i : Nat} (hx : x<t) (hm : t+11=249856+34359738368*k)
    (hi : i<31) (hp : 0<run t x (11+i)) (hz : run t x (11+i+1)=0) : False := by
  have h1 := division (interior hx (11+i))
  rw [run] at hz
  rw [hz] at h1
  have e : 2*run t x (11+i)=t+(11+i)+1 := by
    by_cases h : bit (t+(11+i)) (run t x (11+i))=0
    · rw [h,Nat.mul_zero] at h1; omega
    · rw [show bit (t+(11+i)) (run t x (11+i))=1 by omega,Nat.mul_one] at h1
      omega
  let d := min 34 (11+i)
  let a := 11+i-d
  have ad : a+d=11+i := by unfold a d; omega
  have hd : d≤34 := by unfold d; omega
  let u := 2^(34-d)*k
  have hu : 2^d*u=17179869184*k := by
    unfold u
    rw [←Nat.mul_assoc,←Nat.pow_add,show d+(34-d)=34 by omega]
  have h := gate_sound (interior hx a) d (249856+i) ((249857+i)/2+1) (u*2) u true
    (by rw [←Nat.mul_assoc,hu];omega) (by omega)
    (by rw [hu,←compose,ad];omega) (by simp)
  have hf : gate d (249856+i) ((249857+i)/2+1) true=false :=
    short_table ⟨i,hi⟩ (by change (i+1)%2=0;omega)
  rw [hf] at h
  contradiction

theorem delay32 {t x k : Nat} (hx : x<t) (hm : t+11=249856+34359738368*k)
    (hp : 0<run t x 11) (i : Nat) (hi : i<32) : 0<run t x (11+i) := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    exact Nat.pos_of_ne_zero (fun hz => no_last hx hm (by omega : i<31) (ih (by omega)) hz)

theorem miss_eight {n x : Nat} (hx : x<n) (hn : (n+8)%256=245)
    (hy : let y := run n x 8 % 256
          y=21 ∨ y=20 ∨ y=16 ∨ y=15 ∨ y=143 ∨ y=142 ∨ y=138 ∨ y=137) :
    False := by
  let g := n+8+2-run n x 8
  have := interior hx 8
  have he : run n x 8 + g = n+8+2 := by unfold g; omega
  have h := gate_sound hx 8 245 (g%256) ((n+8)/256) (g/256) true
    (by omega) (by decide) (by omega) (by simp)
  have reject (a : Nat) (ha : a=226 ∨ a=227 ∨ a=231 ∨ a=232 ∨
                               a=104 ∨ a=105 ∨ a=109 ∨ a=110) : gate 8 245 a true=false := by
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have hf := reject (g%256) (by dsimp only at hy; omega)
  rw [hf] at h
  contradiction

end PairDebt
