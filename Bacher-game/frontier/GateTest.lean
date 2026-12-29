import GateSpike

namespace BCert.Advance.Fast
open BCert.Window
variable {g witness : Word} {L : Field} {m p r s t : Nat}

/-- In the prefix of length c+1 the last drop must be
    immediately preceded by a rise. -/
def isolatedDrop (g witness : Word) (c : Nat) :=
  ∃ x, 2≤x ∧ x≤c ∧ witness (x-2) ∧ spike g x ∧ ∀ j, x<j → j≤c → g (j-1) → g j

theorem lastSingle.isolated (h : lastSingle g witness p s) (fit : p+2≤2*s) :
    isolatedDrop g witness (p/2+1) := by
  obtain ⟨x,u,l,v,_,_,paid,b,q,y⟩ := h
  refine ⟨x,l,by omega,paid,b,?_⟩
  intro j a e on
  by_cases pre : j≤u
  · exact False.elim (q (j-1) (by omega) (by omega) on)
  exact y j (by omega) (by omega)

theorem inactive (fit : r≤s)
    (drop : g (r-2) ∧ g (r-1) ∧ ¬g r)
    (last : ∀ i, r<i → i≤s → g (i-1) → g i) :
    ¬isolatedDrop g witness s := by
  rintro ⟨x,_,_,_,b,t⟩
  by_cases later : r<x
  · exact b.2.2 (last x later (by omega) b.2.1)
  by_cases early : x<r
  · exact drop.2.2 (t r early fit drop.2.1)
  rw [show r=x by omega] at drop
  exact b.1 drop.1

theorem fastWindow (Q : Third L (m+1) (p+2))
    (B : Bridge L m p) (R : Laws L) (pos : 1≤r) (fit : 2*r<m+1)
    (on : setAt L (m+1) (p+2) r) :
    isolatedDrop (control L m p) (witnessRow L m p) (p/2+1) := by
  have loc := (Q.toTop.lit R pos fit on).1
  have idx := B.idx
  have ep := B.ep
  have off : site (m+1) (p+2) r-2=gateEnd m p+2*(p/2+r)-1 := by
    unfold site gateEnd
    rw [show p+2-1=p+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  have d := ((Q.toTop.tile pos fit).detect R).mp on
  rw [off] at d
  have lo : p+2≤2*(p/2+r) := by omega
  exact (B.controls R lo (by omega) d).isolated lo

#print axioms lastSingle.isolated
#print axioms inactive
#print axioms fastWindow
end BCert.Advance.Fast
