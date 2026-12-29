import FlowSeparate
import FlowAlign

/-!
On simultaneous alternating prescriptions, at least three of every
four even ones in the interior are already present before the last step.
-/
namespace BCert.Row12.Neighbors
open Window Horizon Powers
variable {L : Set Pos} {k n N a r m : ℕ}

structure Tracks (L : Set Pos) (k N : ℕ) : Prop where
  high : 3*N+100 < k
  side : k%3=2
  below (r : ℕ) : 2 ≤ r → r ≤ N → (Ends.atHeap L k r ↔ r%2=0)
  top (r : ℕ) : 6 ≤ r → r ≤ N → r%2=0 → (earlyUpper L k r ↔ r%4=2)

theorem tracks (law : IsPSet L) (dry : Dry L n) (a : Align n N) :
    Tracks L (2*n+1) N := by
  have b := a.big
  have p := a.six
  refine ⟨by omega,by omega,fun r lo fit =>
    bottom law dry (by omega) (a.lowerMark lo fit),?_⟩
  intro r lo fit even
  rw [above law dry (by omega) (a.upperMark lo even fit) (by omega)]
  omega

theorem Tracks.low (tr : Tracks L k N) (law : IsPSet L)
    (lo : 2≤r) (fit : r≤N) (odd : r%2=1) : ¬earlyLower L k r := by
  have hi := tr.high
  exact fun h => by
    have := (tr.below r lo fit).mp (fast_mono law (by omega) (by omega) (by omega) h)
    omega

theorem Tracks.highBit (tr : Tracks L k N) (law : IsPSet L)
    (lo : 6≤r) (fit : r≤N) (ev : r%4=0) : earlyLower L k r := by
  have hi := tr.high
  have on := (tr.below r (by omega) fit).mpr (by omega)
  by_contra no
  have top := (alone law (by omega) (by omega) (by omega) on no).2
  have := (tr.top r lo fit (by omega)).mp top
  omega

theorem Tracks.either (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21≤a) (fit : a+8≤N) (mod : a%4=1) :
    earlyLower L k (a+1) ∨ earlyLower L k (a+5) := by
  have hi := tr.high
  have side := tr.side
  have yes (r : ℕ) (l : 2≤r) (h : r≤N) (odd : r%2=1) :
      ¬Ends.atHeap L k r := fun x => by have := (tr.below r l h).mp x;omega
  by_contra! deny
  apply Counterflow.separate (a:=a-4) law (by omega : 12≤k) (by omega)
    (by omega) (by unfold width fastTime;omega)
  · exact (tr.top _ (by omega) (by omega) (by omega)).mpr (by omega)
  · exact yes _ (by omega) (by omega) (by omega)
  · exact (tr.below _ (by omega) (by omega)).mpr (by omega)
  · exact yes _ (by omega) (by omega) (by omega)
  · exact yes _ (by omega) (by omega) (by omega)
  · rw [show a-4+5=a+1 by omega]
    exact (alone law (by omega) (by omega) (by omega)
      ((tr.below _ (by omega) (by omega)).mpr (by omega)) deny.1).1
  rw [show a-4+9=a+5 by omega]
  exact (alone law (by omega) (by omega) (by omega)
    ((tr.below _ (by omega) (by omega)).mpr (by omega)) deny.2).1

theorem double {v : Word} (p : ¬v r) (q : v (r+1)) (t : ¬v (r+2)) :
    delta v r + delta v (r+1)=2 := by
  simp [delta,p,q,t,show r+1+1=r+2 by omega]

theorem Tracks.octet (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21≤a) (fit : a+8≤N) (mod : a%4=1) :
    6 ≤ changes (earlyLower L k) a 8 := by
  have pay (r) (l : a≤r) (h : r≤a+6) (o : r%2=1) (on : earlyLower L k (r+1)) :=
    double (tr.low law (by omega : 2≤r) (by omega) o) on
      (tr.low law (by omega) (by omega) (by omega))
  have x := pay (a+2) (by omega) (by omega) (by omega)
    (tr.highBit law (by omega) (by omega) (by omega))
  have y := pay (a+6) (by omega) (by omega) (by omega)
    (tr.highBit law (by omega) (by omega) (by omega))
  rw [show a+2+1=a+3 by omega] at x
  rw [show a+6+1=a+7 by omega] at y
  simp only [changes,total,Nat.add_zero]
  rcases tr.either law lo fit mod with one|five
  · have := pay a (by omega) (by omega) (by omega) one
    omega
  have z := pay (a+4) (by omega) (by omega) (by omega) five
  rw [show a+4+1=a+5 by omega] at z
  omega

theorem Tracks.repeat (tr : Tracks L k N) (law : IsPSet L)
    (lo : 21≤a) (fit : a+8*m≤N) (mod : a%4=1) :
    6*m ≤ changes (earlyLower L k) a (8*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have next := tr.octet law (by omega : 21≤a+8*m) (by omega) (by omega)
    unfold changes at *
    rw [Nat.mul_succ,Nat.mul_succ,splitCost (l:=8*m) (by omega : 8*m≤8*m+8),Nat.add_sub_cancel_left]
    exact Nat.add_le_add (ih (by omega)) next

#print axioms tracks
#print axioms Tracks.highBit
#print axioms Tracks.either
#print axioms Tracks.octet
#print axioms Tracks.repeat
end BCert.Row12.Neighbors
