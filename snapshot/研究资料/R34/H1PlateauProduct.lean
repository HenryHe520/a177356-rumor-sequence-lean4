import H1TaggedColumn

namespace RumorH1.PlateauProduct
open RumorH1 RumorH1.Columns RumorH1.TaggedColumn RumorH1.MirrorCount
  RumorH1.SmallHit RumorH1.UnitChain RumorH1.SignedTail RumorH1.ResetReadout

def pair (Y u h : Nat) := tagged Y u 1 1 h + tagged Y u 1 (u+1) h

def factors (Y : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => factors Y c n * (Y^(c n)+Y)

theorem split_return {t z d} (ht : 4 ≤ t) (hz : 1 ≤ z) (hu : z ≤ t)
    (hf : FirstSmall t z d 1) (Y k : Nat) :
    tagged Y t z z (d+k) = Y^(mirrors t z d)*pair Y (t+d) k ∧
    tagged Y t z (t+2-z) (d+k) = (if z=1 then Y else 1)*pair Y (t+d) k := by
  induction d generalizing t z with
  | zero => have := hf.1; omega
  | succ d ih =>
    let v := 2*z%(t+1)
    have hv : v < t+1 := Nat.mod_lt _ (by omega)
    have he : run (t+1) v d=1 := by
      have := hf.2.2.1
      rw [restart] at this; exact this
    rw [show d+1+k=d+k+1 by omega,mirrors]
    by_cases hd : d=0
    · subst d
      have hc : 2*z=t+2 := by
        change 2*z%(t+1)=1 at he
        by_cases hl : 2*z<t+1
        · rw [Nat.mod_eq_of_lt hl] at he; omega
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at he; omega
      rw [show t+2-z=z by omega,if_neg (by omega : z ≠ 1),
        if_neg (by omega : 2*z ≠ t+3),mirrors,Nat.zero_add,center ht hc]
      simp [pair]
    have hp : 2 ≤ v := hf.2.2.2 1 (by decide) (by omega)
    have hf' : FirstSmall (t+1) v d 1 := by
      refine ⟨by omega,by decide,he,?_⟩
      intro i hi hid
      have h := hf.2.2.2 (i+1) (by omega) (by omega)
      rw [restart] at h
      exact h
    obtain ⟨h1,h2⟩ := continue_pair ht hz hu (rfl : v=2*z%(t+1)) hp Y (d+k)
    obtain ⟨h3,h4⟩ := ih (by omega) (by omega) (by omega) hf'
    rw [show t+1+2-v=t+3-v by omega,if_neg (by omega : v ≠ 1),Nat.one_mul] at h4
    rw [h1,h2,h3,h4,show t+(d+1)=t+1+d by omega,Nat.pow_add,Nat.mul_assoc]
    split <;> simp [v]

theorem link_product {u v} (ht : 16 ≤ u) (hl : Link u v) (Y k : Nat) :
    pair Y u (v-u+k) = (Y^(mirrors u 1 (v-u))+Y)*pair Y v k := by
  obtain ⟨d,rfl,hm⟩ := hl
  have hf := (first_small_iff_min_raw (A:=u) (y:=1) (by omega) (by omega)).mpr hm
  obtain ⟨ha,hb⟩ := split_return (by omega) (by decide) (by omega) hf Y k
  rw [show u+2-1=u+1 by omega,if_pos rfl] at hb
  rw [Nat.add_sub_cancel_left,pair,ha,hb,Nat.add_mul]

theorem prefix_product {s} (hc : Chain s) (Y n k : Nat) :
    pair Y (s 0) (s n-s 0+k) = factors Y (digit s) n * pair Y (s n) k := by
  induction n generalizing k with
  | zero => simp [factors]
  | succ n ih =>
    have ht := (chain_run hc n).2.1.1
    have := (chain_run hc n).1
    have := (link_spec ht (hc.2 n)).1
    rw [show s (n+1)-s 0+k=s n-s 0+(s (n+1)-s n+k) by omega,
       ih,link_product ht (hc.2 n),factors,digit_mirrors hc,Nat.mul_assoc]

theorem pair_one {u} (hu : 4 ≤ u) (Y : Nat) : pair Y u 1=1 := by
  have h := Nat.mod_eq_of_lt (by omega : 2*1<u+1)
  simp only [pair,tagged,h,if_neg (by omega : ¬u+1 ≤ 2*1),
    if_pos (by omega : u+1 ≤ 2*(u+1))]
  simp [show 2*(u+1)-(u+1) ≠ 2 by omega,show 2*(u+1) ≠ 2 by omega]

theorem endpoint {s} (hc : Chain s) (Y n : Nat) :
    pair Y (s 0) (s n-s 0+1) = factors Y (digit s) n := by
  have := (chain_run hc n).2.1.1
  rw [prefix_product hc,pair_one (by omega),Nat.mul_one]

theorem readout_pair {u} (hu : 4 ≤ u) (ho : u%2=1) (h : Nat) :
    readout u h = pair 1 u h := by
  rw [readout,TwoColumn.single_column hu ho,pair,plain,plain]
  exact (TwoColumn.pair_column hu (by decide) (by omega) (by omega) h).symm

end RumorH1.PlateauProduct
