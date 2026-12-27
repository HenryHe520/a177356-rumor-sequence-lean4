import H1Half
namespace RumorH1.Strict
open RumorH1 RumorH1.Bits RumorH1.Dyadic RumorH1.SecondDiff RumorH1.Complexity
  RumorH1.Entropy RumorH1.Half RumorH1.Four

variable {t x v : Nat}

private theorem concat (t x a k l : Nat) :
    word t x a (k+l) = word t x a k ++ word t x (a+k) l := by
  unfold word
  rw [bits_append _ _ k l,← run_add,Nat.add_assoc]

private theorem pair_complete {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) (hle : xs.length^2 ≤ 2^v) (a b : Nat) :
    ∃ c, word t x c (v+v) = word t x a v ++ word t x b v := by
  let ps := xs.flatMap (fun w => xs.map (fun q => w ++ q))
  have hlen : ∀ zs : List (List Nat),
      (zs.flatMap (fun w => xs.map (fun q => w ++ q))).length =
      zs.length * xs.length := by
    intro zs
    induction zs with
    | nil => simp
    | cons w zs ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  have hl : ps.length ≤ 2^v := by unfold ps; rw [hlen,← Nat.pow_two]; exact hle
  have hm : ∀ i j, word t x i v ++ word t x j v ∈ ps :=
    fun i j => List.mem_flatMap.mpr ⟨_,hc i,List.mem_map.mpr ⟨_,hc j,rfl⟩⟩
  apply Classical.byContradiction
  intro hno
  have hd : Cover t x (v+v) (ps.erase (word t x a v ++ word t x b v)) := by
    intro c
    rw [List.mem_erase_of_ne (fun he => hno ⟨c,he⟩),concat]
    exact hm c (c+v)
  have hz := square_bound hx hn hd
  rw [List.length_erase_of_mem (hm a b),Nat.pow_add,Nat.pow_two] at hz
  have h0 := Nat.two_pow_pos v
  have hlt : ps.length-1 < 2^v := by omega
  exact Nat.not_lt_of_ge hz (Nat.mul_lt_mul_of_lt_of_lt hlt hlt)

private theorem bit_exists (hx : x ≤ t) (hn : ¬ Dies t x) (m b : Nat)
    (hb : b = 0 ∨ b = 1) : ∃ i, word t x (i+m) 1 = [b] := by
  apply Classical.byContradiction
  intro hno
  have hc : Cover (t+m) (run t x m) 1 [[1-b]] := by
    intro i
    have hne : word t x (i+m) 1 ≠ [b] := fun he => hno ⟨i,he⟩
    have he : word (t+m) (run t x m) i 1 = word t x (i+m) 1 := by
      unfold word; rw [Nat.add_comm i m,run_add,Nat.add_assoc]
    rw [he]
    simp only [word,bits,bit,List.mem_singleton,List.cons.injEq] at hne ⊢
    split <;> simp_all <;> omega
  obtain ⟨k,hk⟩ := dies_of_square (run_le_layer hx m) hc (by change 1^2 < (2:Nat)^1; decide)
  exact hn ⟨m+k,by rw [run_add]; exact hk⟩

private theorem all_words {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hc : Cover t x v xs) (hle : xs.length^2 ≤ 2^v) (w : List Nat)
    (hw : ∀ b ∈ w, b = 0 ∨ b = 1) (hl : w.length ≤ v) :
    ∃ a, word t x a w.length = w := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons b w ih =>
    obtain ⟨a,ha⟩ := ih (fun y hy => hw y (by simp [hy])) (by simp at hl; omega)
    obtain ⟨i,hi⟩ := bit_exists hx hn (v-1) b (hw b (by simp))
    obtain ⟨c,hc'⟩ := pair_complete hx hn hc hle i a
    rw [concat] at hc'
    obtain ⟨h1,h2⟩ := List.append_inj hc' (by unfold word; rw [bits_length,bits_length])
    have hpos : v-1+1 = v := by simp at hl; omega
    have h3 : word t x (c+(v-1)) 1 = [b] := by
      rw [← hi]
      have he := h1
      rw [← hpos,concat,concat t x i] at he
      exact List.append_inj_right he (by unfold word; rw [bits_length,bits_length])
    have h4 : word t x (c+v) w.length = w :=
      (bits_prefix_eq (by simp at hl; omega) h2).trans ha
    refine ⟨c+(v-1),?_⟩
    rw [List.length_cons,Nat.add_comm w.length 1,concat,h3,Nat.add_assoc c (v-1) 1,hpos,h4]
    rfl

theorem strict_square {xs : List (List Nat)} (hx : x ≤ t) (hn : ¬ Dies t x)
    (hv : 1 ≤ v) (hc : Cover t x v xs) : 2^v < xs.length^2 := by
  apply Nat.lt_of_not_ge
  intro hle
  have hlt : xs.length < 2^v := by
    have h0 := Nat.pow_le_pow_right (by decide : 0 < 2) hv
    rw [Nat.pow_one] at h0
    apply Nat.lt_of_not_ge
    intro h
    have hh := Nat.mul_le_mul (Nat.le_trans h0 h) h
    rw [Nat.pow_two] at hle
    omega
  have hmem : ∀ i ≤ xs.length, natToBits v i ∈ xs := by
    intro i _
    obtain ⟨a,ha⟩ := all_words hx hn hc hle _ (natToBits_mem v i)
      (by rw [natToBits_length]; exact Nat.le_refl _)
    rw [natToBits_length] at ha
    rw [← ha]; exact hc a
  obtain ⟨i,j,hij,hj,he⟩ := list_collision xs (natToBits v) hmem
  have hh := congrArg Cw he
  rw [Cw_natToBits v i (by omega),Cw_natToBits v j (by omega)] at hh
  omega

end RumorH1.Strict
