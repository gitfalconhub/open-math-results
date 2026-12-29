import FourWitness

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p s j r t a n : Nat}


theorem Four.noKeep (Q : Four L i p) (R : Laws L)
    (lo : 4≤j) (le : j≤r) (hi : 2*r<p)
    (run : streak (flat L (i-3) p) j r) (dark : ¬beam L i (p+2) j) :
    ¬beam L i (p+2) r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases eq : j=r
    · rwa [←eq]
    rw [Q.copy R (by omega) hi (run r le (Nat.le_refl _))]
    exact ih (r-1) (by omega) (by omega) (by omega) (fun u x y => run u x (by omega))

/-- An intervening mixed entry requires a *second* one-run of the
control word before the later witness's isolated one. -/
theorem Four.buffer (Q : Four L i p) (R : Laws L)
    (left : freshFlat L i p j) (right : freshFlat L i p t)
    (lt : j<r) (hi : r+2≤t) (on : setAt L i (p+2) r) :
    ∃ u, j<u ∧ u<t-2 ∧ control L (i-3) p u := by
  have sz := Q.idx
  have a := Q.prev.toEdgeZone
  have eu := (Q.matchSite R right).2.2.1.1
  obtain ⟨lo,_,dark,_,one⟩ := left
  obtain ⟨up,h,_,off,yes⟩ := right
  have current := Q.toTop.lit R (by omega) (by omega) on
  have trigger := a.entry R (by omega) (by omega) off yes
  apply Classical.byContradiction
  intro none
  have zero : quiet (control L (i-3) p) j (t-2) := by
    intro u x y
    by_cases e : u=j
    · rw [e];exact a.forbidden R one
    by_cases g : u=t-2
    · rwa [g]
    exact fun light => none ⟨u,by omega,by omega,light⟩
  have persist := a.persist R (by omega) zero trigger one
  exact Q.noKeep R lo (by omega) (by omega) (fun u x y => persist u x (by omega)) dark current

theorem Four.spacing (Q : Four L i p) (R : Laws L)
    (left : freshFlat L i p j) (right : freshFlat L i p t)
    (lt : j<r) (hi : r+2≤t) (on : setAt L i (p+2) r) :
    j+4≤t := by
  obtain ⟨u,x,y,_⟩ := Q.buffer R left right lt hi on
  omega

#print axioms Four.noKeep
#print axioms Four.buffer
#print axioms Four.spacing
end BCert.Advance.Fast
