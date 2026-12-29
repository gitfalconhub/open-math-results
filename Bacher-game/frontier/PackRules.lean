import PackStencil

namespace BCert.Counterflow
open BCert.Row12.SecondStrip (signed three four)
variable {a b i s t z : Nat} {L : Advance.Field}

theorem size (p : Interior b i s) (h : site a t z = true) : 2 ≤ i-a := by
  have ha := (of_decide_eq_true h).1
  have big := p.large
  have form := p.size
  omega

theorem rules (u : Temperature L) (p : Interior b i s) : Rules (excerpt L b i s) := by
  constructor
  · intro a t z k loc
    apply four
    have main := u.law.left (size p loc) (height p loc)
    have ⟨ha,ht,hz,_⟩ := of_decide_eq_true loc
    rw [show i-a-1=i-(a+1) by omega,west p hz,lag p ha ht] at main
    exact main.trans ⟨fun h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩⟩
  · intro a t z k loc
    apply three
    have next := u.law.right (size p loc) (height p loc)
    rw [show i-a-1=i-(a+1) by omega,west p (of_decide_eq_true loc).2.2.1] at next
    exact next
  · intro a t z k h
    apply four
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have mid := u.law.middle (size p h.1) (height p h.1)
    rw [show i-a-1=i-(a+1) by omega,west p (of_decide_eq_true h.1).2.2.1,
      gate p h.1,h.2, and_iff_right rfl] at mid
    exact mid
  · intro a t z h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact Advance.switchOff u.law (size p h.1) (height p h.1) ((gate p h.1).trans h.2)
  · exact fun _ _ _ h => noEven u p h
  · intro a t z h
    apply signed
    rw [beq_iff_eq]
    exact oddD u p h
  · exact fun _ _ _ h => signed (red u p h).1
  · exact fun _ _ _ h => signed (red u p h).2.1
  · exact fun _ _ _ h => (red u p h).2.2
  · exact fun _ _ _ h => (black u p h).1
  · exact fun _ _ _ h => (black u p h).2.1
  · exact fun _ _ _ h => (black u p h).2.2
  · exact fun _ _ _ k h => reverse k (white u p h).1
  · intro a t z k h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    apply reverse k
    exact (white u p h.1).2.1.trans (and_iff_right h.2)
  · exact fun _ _ _ k h => reverse k (white u p h).2.2

end BCert.Counterflow
#print axioms BCert.Counterflow.rules
