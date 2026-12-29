import GateSpan

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {m p s r : Nat}

theorem Bridge.boundary (Q : Bridge L m p) (R : Laws L) (hit : marked L m p 1) :
    flat L m p ((m-1)/2) := by
  obtain ⟨hm,om,bg,_,u⟩ := Q.toEdgeZone.space
  have q := Q.toEdgeZone.mp
  have w := Q.idx
  have odd := Q.odd
  have height : gateEnd m p=m*p+m := Nat.mul_succ _ _
  have north := evenOff (Q.north (gateEnd m p) (by omega)) (by omega) odd
  have up : ∀ j≥m*p, Regular L (m-1) j :=
    fun j hj => Q.north _ (by omega)
  have neg := toggleD R (by omega : 3≤m) om (by have := Q.big;omega) Q.ep
    (by omega) up (by omega : m*p≤gateEnd m p-1) (by change gateEnd m p-1 < gateEnd m p;omega)
  have off : ¬D L m (gateEnd m p) := by
    unfold marked at hit
    rw [show gateEnd m p+2*1-1=gateEnd m p+1 by omega] at hit
    exact ((R.right (by omega : 2≤m) (by omega : 2*m<gateEnd m p+1)).mp hit).2.1
  apply Classical.byContradiction
  intro no
  apply off
  refine (R.right (by omega) (by omega)).mpr ⟨north.2.1,
    fun x => (by omega : ¬(gateEnd m p-1)%2=1) (neg.mp x),?_⟩
  intro h
  apply ((R.middle (by omega : 2≤m) (by omega : 2*m<gateEnd m p)).mp h).2.2.2.2
  apply (R.left (by omega) (by omega)).mpr
  rw [show gateEnd m p-m=m*p by omega]
  refine ⟨north.1,?_,Q.toEdgeZone.noFirst R,Q.toEdgeZone.block R (by omega) (by omega)⟩
  rwa [show gateEnd m p-1=m*p+2*((m-1)/2) by omega]

/-- The preceding run of ones has length one, then at least one zero,
    then a string of ones containing the current site. -/
def lastSingle (v witness : Word) (p s : Nat) : Prop :=
  ∃ x t, 2≤x ∧ 2*x≤p+2 ∧ x<t ∧ t≤s ∧
    witness (x-2) ∧ spike v x ∧ quiet v x (t-1) ∧ streak v t s

theorem Bridge.trace (Q : Bridge L m p) (R : Laws L)
    (lo : 1≤s) (fit : 2*s<m) (mark : marked L m p s) :
    lastSingle (control L m p) (witnessRow L m p) p s ∨
    (streak (control L m p) 1 s ∧ flat L m p ((m-1)/2)) := by
  induction s using Nat.strongRecOn with
  | ind j ih =>
    have yes := Q.signal R lo mark
    by_cases entry : j=1
    · subst j
      exact .inr ⟨fun i l u => by rwa [show i=1 by omega],Q.boundary R mark⟩
    rcases Q.prev R (by omega) mark with hit|bit
    · rcases ih (j-1) (by omega) (by omega) (by omega) hit with
        ⟨x,t,l,h,r,w,paid,b,q,v⟩ | ⟨f,g⟩
      · refine .inl ⟨x,t,l,h,r,by omega,paid,b,q,?_⟩
        intro i a c
        by_cases last : i=j
        · rwa [last]
        exact v i a (by omega)
      refine .inr ⟨?_,g⟩
      intro i hi up
      by_cases last : i=j
      · rwa [last]
      exact f i hi (by omega)
    obtain ⟨x,l,u,h,paid,b,q⟩ := Q.toEdgeZone.flatTrace R Q.earlier (by omega) bit
    exact .inl ⟨x,j,l,h,by omega,Nat.le_refl _,paid,b,q,fun i a c => by rwa [show i=j by omega]⟩

theorem Bridge.controls (Q : Bridge L m p) (R : Laws L)
    (start : p+2 ≤ 2*s) (fit : 2*s<m) (mark : marked L m p s) :
    lastSingle (control L m p) (witnessRow L m p) p s := by
  have h := Q.toEdgeZone.space
  rcases Q.trace R (by omega) fit mark with pay|⟨all,bit⟩
  · exact pay
  obtain ⟨x,lo,_,hi,_,b,_⟩ := Q.toEdgeZone.flatTrace R Q.earlier (by omega) bit
  exact False.elim (b.2.2 (all x (by omega) (by omega)))

theorem lastSingle.noDouble {v witness : Word} (h : lastSingle v witness p s)
    (lo : 2≤r) (fit : r≤s) (drop : v (r-2) ∧ v (r-1) ∧ ¬v r)
    (last : ∀ i, r<i → i≤s → v (i-1) → v i) : False := by
  obtain ⟨x,t,a,_,u,w,_,b,q,y⟩ := h
  by_cases later : r<x
  · exact b.2.2 (last x later (by omega) b.2.1)
  by_cases early : r<t
  · by_cases same : r=x
    · subst r;exact b.1 drop.1
    exact q (r-1) (by omega) (by omega) drop.2.1
  exact drop.2.2 (y r (by omega) fit)

#print axioms Bridge.boundary
#print axioms Bridge.trace
#print axioms Bridge.controls
#print axioms lastSingle.noDouble
end BCert.Advance.Fast
