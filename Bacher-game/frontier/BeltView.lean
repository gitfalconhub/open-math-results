import BeltPhysics

namespace BCert.Late
open Counterflow Advance
open BCert.Row12.SecondStrip (sign r3 r4 three four)

def scope (a t z : Nat) := decide (a ≤ 4 ∧ t ≤ 4 ∧ 1 ≤ z)

structure View (w : Surface) (h : Nat) : Prop where
  main : ∀ a t z k, scope a t z = true →
    r4 k (w.E a t z) (w.E (a+1) t z) (w.E a t (z-1))
      (w.H a t (z-1)) (w.E a (t+1) (z+a))
  next : ∀ a t z k, scope a t z = true →
    r3 k (w.D a t z) (w.D (a+1) t z) (w.D a t (z-1)) (w.H a t z)
  mixed : ∀ a t z k, (scope a t z && gateAt h a t z 1) = true →
    r4 k (w.H a t z) (w.D (a+1) t z) (w.H (a+1) t z)
      (w.H a t (z-1)) (w.E a t z)
  shut : ∀ a t z, (scope a t z && gateAt h a t z 0) = true → w.H a t z → False
  wash : ∀ a z, (below h a 1 z 2 1 && (a==1 || a==3) && z%2==0)=true →
    w.E a 1 z → False
  drift : ∀ z, gateAt h 3 2 z 0 = true → sign (w.D 3 2 z) (z%2==1)
  fixed : ∀ t z, below h 5 t z t 1=true → sign (w.D 5 t z) (z%2==1)
  offE : ∀ t z, (below h 5 t z t 1 && z%2==1)=true → w.E 4 t z → False
  offD : ∀ t z, (below h 5 t z t 1 && z%2==1)=true → w.D 4 t z → False
  offH : ∀ t z, (below h 5 t z t 1 && z%2==1)=true → w.H 4 t z → False
  invE : ∀ t z k, (below h 5 t z t 1 && z%2==0)=true → inv k (w.E 4 t z) (w.E 4 (t+1) (z+4))
  invH : ∀ t z k, (below h 5 t z t 1 && z%2==0 && gateAt h 4 t z 1)=true →
    inv k (w.H 4 t z) (w.E 4 t z)
  invD : ∀ t z k, (below h 5 t z t 1 && z%2==0)=true → inv k (w.D 4 t z) (w.H 4 t z)

theorem view {L : Field} {q r h : Nat} (u : Temperature L) (p : Belt q r h) :
    View (tile L q r) h := by
  have b := p.big
  constructor
  · intro a t z k loc
    apply four
    obtain ⟨ha,ht,hz⟩ := of_decide_eq_true loc
    have eq := u.law.left (by omega : 2 ≤ 6*q+2-a) (room (z:=z) (t:=t) p (by omega))
    rw [show 6*q+2-a-1=6*q+2-(a+1) by omega,previous p hz,older p (by omega) (by omega)] at eq
    exact eq.trans ⟨fun h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩⟩
  · intro a t z k loc
    apply three
    obtain ⟨ha,ht,hz⟩ := of_decide_eq_true loc
    have eq := u.law.right (by omega : 2 ≤ 6*q+2-a) (room (z:=z) (t:=t) p (by omega))
    rw [show 6*q+2-a-1=6*q+2-(a+1) by omega,previous p hz] at eq
    exact eq
  · intro a t z k loc
    apply four
    obtain ⟨l,g⟩ := (Bool.and_eq_true _ _).mp loc
    obtain ⟨ha,ht,hz⟩ := of_decide_eq_true l
    have eq := u.law.middle (by omega : 2 ≤ 6*q+2-a) (room (z:=z) (t:=t) p (by omega))
    rw [show 6*q+2-a-1=6*q+2-(a+1) by omega,previous p hz,exactGate p g,
      and_iff_right rfl] at eq
    exact eq
  · intro a t z loc
    obtain ⟨l,g⟩ := (Bool.and_eq_true _ _).mp loc
    obtain ⟨ha,ht,hz⟩ := of_decide_eq_true l
    exact switchOff u.law (by omega : 2 ≤ 6*q+2-a) (room (z:=z) (t:=t) p (by omega))
      (exactGate p g)
  · exact fun _ _ h => excluded u p h
  · exact fun _ h => closedD u p h
  · exact fun _ _ h => fifthD u p h
  · exact fun _ _ h => (vacant4 u p h).1
  · exact fun _ _ h => (vacant4 u p h).2.1
  · exact fun _ _ h => (vacant4 u p h).2.2
  · exact fun _ _ k h => Counterflow.reverse k (even4 u p h).1
  · intro t z k loc
    obtain ⟨l,g⟩ := (Bool.and_eq_true _ _).mp loc
    apply Counterflow.reverse k
    exact (even4 u p l).2.1.trans (and_iff_right (exactGate p g))
  · exact fun _ _ k h => Counterflow.reverse k (even4 u p h).2.2

#print axioms view
end BCert.Late
