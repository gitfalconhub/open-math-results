import FastOutput

/-!
A diagonal step transports a D one through a closed quotient.
Two such diagonals yield an extra exclusion for the update.
-/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {i b r x y : Nat}

theorem diagD (R : Laws L) (big : 3≤i) (high : 2*i+1<x)
    (closed : x/i%2=0) (prev : D L (i-1) (x-1)) : D L i x := by
  have no := (dOff R (by omega : 2≤i) (by omega : 2*i<x-1) prev).1
  exact (R.right (by omega) (by omega)).mpr
      ⟨fun p => ((R.right (by omega : 2≤i-1) (by omega : 2*(i-1)<x)).mp p).2.1 prev,
        no,switchOff R (by omega) (by omega) closed⟩

theorem closeLag (R : Laws L) (big : 14≤i) (high : 2*i+8<y)
    (c1 : D L (i-5) (y-5)) (c2 : D L (i-5) (y-3))
    (g1 : (y-4)/(i-4)%2=0) (g2 : (y-2)/(i-4)%2=0)
    (a1 : (y-3)/(i-3)%2=0) (a2 : (y-1)/(i-3)%2=0)
    (m : (y-1)/(i-1)%2=1) : ¬E L (i-1) y := by
  have l1 := diagD R (by omega) (by omega) g1 c1
  have l2 := diagD R (by omega) (by omega) g2 c2
  have d1 := diagD R (by omega) (by omega) a1 l1
  have d2 := diagD R (by omega) (by omega) a2 l2
  have z := dOff R (by omega : 2≤i-2) (by omega : 2*(i-2)<y-1) d2
  have dd : ¬D L (i-3) (y-2) :=
    fun t => ((R.right (by omega : 2≤i-3) (by omega : 2*(i-3)<y-2)).mp t).2.1 d1
  have e := (dOff R (by omega : 2≤i-2) (by omega : 2*(i-2)<y-3) d1).1
  exact noPrevious R (by omega) (by omega) m z.1 z.2
    (hOff R (by omega) (by omega) dd e) (by omega)

theorem emptyWest (R : Laws L) (hi : 10≤i) (high : 3*i+4<x)
    (closed : (x-2)/(i-1)%2=0)
    (zero : ¬E L (i-1) (x-i)) (one : E L (i-1) x) : ¬E L (i-2) (x-2) := by
  intro left
  have u := ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<x)).mp one).2.1
  refine u ((R.left (by omega) (by omega)).mpr ⟨?_,?_,?_,switchOff R (by omega) (by omega) closed⟩)
  · exact fun w => ((R.left (by omega : 2≤i-2) (by omega : 2*(i-2)<x-1)).mp w).2.1 left
  · exact fun w => ((R.left (by omega : 2≤i-1) (by omega : 2*(i-1)<x-2)).mp w).1 left
  rwa [show x-1-(i-1)=x-i by omega]

#print axioms diagD
#print axioms closeLag
#print axioms emptyWest
end BCert.Advance.Fast
