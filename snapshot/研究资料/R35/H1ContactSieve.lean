import H1BlockBudget

namespace RumorH1.ContactSieve
open RumorH1 RumorH1.Dyadic RumorH1.EndpointSupport RumorH1.EndpointChoice

def unitOK (M : Nat) : Prop := M%16=0 ∨ M%16=12
def mirrorOK (M : Nat) : Prop := M%8=6 ∨ M%16=8 ∨ M%32=0

private theorem reverse4 {t r} (hs : Slot t 4 r) :
    ∃ a b c d : Nat, (2*a=r ∨ 2*a=t+4+r) ∧
      (2*b=a ∨ 2*b=t+3+a) ∧ (2*c=b ∨ 2*c=t+2+b) ∧
      (2*d=c ∨ 2*d=t+1+c) := by
  obtain ⟨a,h1,ha⟩ := (slot_step t 3 r).mp hs
  obtain ⟨b,h2,hb⟩ := (slot_step t 2 a).mp h1
  obtain ⟨c,h3,hc⟩ := (slot_step t 1 b).mp h2
  obtain ⟨d,_,hd⟩ := (slot_step t 0 c).mp h3
  exact ⟨a,b,c,d,by omega,by omega,by omega,by omega⟩

theorem unit_four {t} (he : (t+5)%2=0) (hs : Slot t 4 1) : unitOK (t+5) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := reverse4 hs
  unfold unitOK
  omega

theorem mirror_four {t} (he : (t+5)%2=0) (hs : Slot t 4 ((t+5)/2)) :
    mirrorOK (t+5) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := reverse4 hs
  unfold mirrorOK
  omega

theorem actual {t x h} (ht : 4 ≤ t) (hp : 1 ≤ x) (hx : x ≤ t)
    (hh : 4 ≤ h) (he : (t+h+1)%2=0) (hr : run t x (h+1)=2) :
    (run t x h=1 ∧ unitOK (t+h+1)) ∨
    (2*run t x h=t+h+3 ∧ mirrorOK (t+h+1)) := by
  have ht' : t+h+1=t+(h-4)+5 := by omega
  rcases readings ht hp hx hr with ⟨hu,hs⟩ | ⟨hv,hs⟩
  · have ha := suffix hs (h-4) (by omega)
    rw [show h-(h-4)=4 by omega] at ha
    rw [ht']; exact .inl ⟨hu,unit_four (by omega) ha⟩
  · have ha := suffix hs (h-4) (by omega)
    rw [show h-(h-4)=4 by omega,ht'] at ha
    rw [ht']; exact .inr ⟨hv,mirror_four (by omega) ha⟩

theorem ambiguous {M} (hu : unitOK M) (hv : mirrorOK M) : M%32=0 := by
  unfold unitOK at hu; unfold mirrorOK at hv; omega

theorem vv_gap {M L} (h1 : mirrorOK M) (h2 : mirrorOK (M+L)) : L%8 ≠ 4 := by
  unfold mirrorOK at *; omega

end RumorH1.ContactSieve
