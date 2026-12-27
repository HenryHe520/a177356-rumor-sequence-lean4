import H1Cutoff
namespace RumorH1.BinaryCost
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.Complexity

def pay (b : Nat) : List Nat → Nat
  | [] => 0
  | a::w => (if a = b then 3 else 173) + pay b w

def mass (b : Nat) : List Nat → Nat
  | [] => 1
  | a::w => (if a = b then 19 else 1) * mass b w

theorem price (b : Nat) (w : List Nat) :
    (20^w.length)^40 ≤ 2^(pay b w) * (mass b w)^40 := by
  induction w with
  | nil => simp [pay,mass]
  | cons a w ih =>
    have hc : (20:Nat)^40 ≤ 2^(if a = b then 3 else 173)*(if a = b then 19 else 1)^40 := by
      split <;> decide
    have hh := Nat.mul_le_mul hc ih
    rw [List.length_cons,pay,mass,Nat.pow_add (2:Nat),Nat.mul_pow,Nat.pow_succ (20:Nat) w.length,
      Nat.mul_pow,Nat.mul_comm ((20^w.length)^40)]
    rw [Nat.mul_mul_mul_comm] at hh
    exact hh

theorem mass_bound (b k : Nat) (w : List Nat) (h : pay b w ≤ 40*k) :
    20^w.length ≤ 2^k*mass b w := by
  have h1 := price b w
  have h2 := Nat.mul_le_mul_right ((mass b w)^40) (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Nat.mul_comm 40 k,Nat.pow_mul,← Nat.mul_pow] at h2
  apply Nat.le_of_not_gt; intro hn
  have hh := Nat.pow_lt_pow_left hn (by decide : (40:Nat) ≠ 0)
  omega

theorem savings (b k : Nat) (w : List Nat) :
    (40*k-pay b w)*20^w.length ≤ 40*(2^k*mass b w) := by
  by_cases hc : 40*k ≤ pay b w
  · rw [Nat.sub_eq_zero_of_le hc,Nat.zero_mul]; omega
  let s := (40*k-pay b w)/40
  have he : pay b w ≤ 40*(k-s) := by unfold s; omega
  have hh := mass_bound b (k-s) w he
  have hs : s ≤ k := by unfold s; omega
  have ht : 40*k-pay b w ≤ 40*2^s := by
    have h0 : s < 2^s := Nat.lt_two_pow_self
    have h1 : 40*k-pay b w < 40*(s+1) := by unfold s; omega
    omega
  have h2 := Nat.mul_le_mul ht hh
  rw [Nat.mul_assoc,← Nat.mul_assoc (2^s),← Nat.pow_add,Nat.add_sub_of_le hs] at h2
  exact h2

def binary : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 => ((binary d).map (0 :: ·)) ++ ((binary d).map (1 :: ·))

theorem total_mass {b : Nat} (hb : b = 0 ∨ b = 1) (d : Nat) :
    ((binary d).map (mass b)).sum = 20^d := by
  have aux : ∀ a (ws : List (List Nat)), ((ws.map (a :: ·)).map (mass b)).sum =
      (if a = b then 19 else 1) * (ws.map (mass b)).sum := by
    intro a ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons,mass,ih,Nat.mul_add]
  induction d with
  | zero => simp [binary,mass]
  | succ d ih =>
    rw [binary,List.map_append,List.sum_append,aux,aux,ih,Nat.pow_succ]
    rcases hb with h|h <;> subst b <;> simp <;> omega

theorem mem_binary {w : List Nat} (hw : ∀ a ∈ w, a = 0 ∨ a = 1) :
    w ∈ binary w.length := by
  induction w with
  | nil => simp [binary]
  | cons a w ih =>
    have h := ih (fun z hz => hw z (by simp [hz]))
    rw [List.length_cons,binary]
    rcases hw a (by simp) with e|e
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨w,h,by rw [e]⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨w,h,by rw [e]⟩)


private theorem removed (f : List Nat → Nat) {w : List Nat} {ys : List (List Nat)}
    (h : w ∈ ys) : f w + ((ys.erase w).map f).sum = (ys.map f).sum := by
  induction ys with
  | nil => simp at h
  | cons a ys ih =>
    by_cases he : a = w
    · subst a; simp
    · have hn : w ≠ a := Ne.symm he
      have hh := ih (by simpa [hn] using h)
      simp [he]; omega

theorem mass_subset (f : List Nat → Nat) (xs ys : List (List Nat)) (hn : xs.Nodup)
    (hs : ∀ w ∈ xs, w ∈ ys) : (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons w xs ih =>
    obtain ⟨hw,hx⟩ := List.nodup_cons.mp hn
    have hr := removed f (hs w (by simp))
    have h1 := ih (ys.erase w) hx (by
      intro a ha
      have hne : a ≠ w := by intro e; subst a; contradiction
      exact (List.mem_erase_of_ne hne).mpr (hs a (by simp [ha])))
    rw [List.map_cons,List.sum_cons]
    omega

theorem price_total (b k d : Nat) (xs : List (List Nat))
    (hl : ∀ w ∈ xs, w.length = d) :
    (40*k*xs.length)*20^d ≤ (xs.map (pay b)).sum*20^d +
      40*(2^k * (xs.map (mass b)).sum) := by
  induction xs with
  | nil => simp
  | cons w xs ih =>
    specialize ih (fun a h => hl a (by simp [h]))
    have h := savings b k w
    rw [hl w (by simp)] at h
    have hh := Nat.mul_le_mul_right (20^d)
      (show 40*k ≤ pay b w+(40*k-pay b w) by omega)
    rw [Nat.add_mul] at hh
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ,
      Nat.add_mul,Nat.mul_add]
    omega

theorem price_lower {b : Nat} (hb : b = 0 ∨ b = 1) (k d : Nat)
    (xs : List (List Nat)) (hn : xs.Nodup) (hl : ∀ w ∈ xs, w.length = d)
    (hbw : ∀ w ∈ xs, ∀ a ∈ w, a = 0 ∨ a = 1) :
    40*k*xs.length ≤ (xs.map (pay b)).sum + 40*2^k := by
  have hh := mass_subset (mass b) xs (binary d) hn (by
    intro w hw; have := mem_binary (hbw w hw); rwa [hl w hw] at this)
  rw [total_mass hb] at hh
  have h1 := Nat.mul_le_mul_left (40*2^k) hh
  rw [Nat.mul_assoc] at h1
  have ht := price_total b k d xs hl
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 20^d from Nat.pow_pos (by decide))
  rw [Nat.add_mul]
  omega


