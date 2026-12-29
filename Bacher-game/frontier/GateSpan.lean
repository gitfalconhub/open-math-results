import GateOrigin

/-!
The support of a late mixed event can be traced to the end
of a single-one run of a fully settled word.
-/
namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {m p s r : Nat}

def streak (v : Word) (a b : Nat) := ∀ j, a≤j → j≤b → v j
def quiet (v : Word) (a b : Nat) := ∀ j, a≤j → j≤b → ¬v j

theorem EdgeZone.forbidden (Q : EdgeZone L m p) (R : Laws L)
    (hit : flat L m p s) : ¬control L m p s := by
  have h := Q.space
  have a := Q.mp
  exact ((R.left (by omega : 2≤m) (by omega : 2*m<m*p+2*s)).mp hit).1

def witnessRow (L : Field) (m p : Nat) : Word := fun j => E L (m-3) ((m-3)*p+2*j)

theorem EdgeZone.witness (Q : EdgeZone L m p) (R : Laws L)
    (lo : 2≤s) (fit : 2*s<m) (zero : ¬flat L m p (s-1))
    (one : flat L m p s) : witnessRow L m p (s-2) := by
  obtain ⟨hm,om,big,gt,en⟩ := Q.space
  have span := Q.mp
  have ep := Q.parity
  obtain ⟨lag,hi⟩ := Q.demand R (by omega) fit zero one
  have f := Q.fork R (t:=gateStart m p+2*s-2) (by omega) (by omega)
    (by omega) (by rwa [show gateStart m p+2*s-2+1=gateStart m p+2*s-1 by omega])
  have start : (m-4)*p+1 ≤ (m-3)*p+2*(s-2) := by
    have := Q.big
    simp only [Nat.sub_mul] at gt ⊢;omega
  have even : ((m-3)*p+2*(s-2))%2=0 := by
    have z : (m-3)*p%2=0 := by rw [Nat.mul_mod,Q.ep];simp
    omega
  apply (evenOn (Q.top _ start) (by omega) even).1.mpr
  intro g
  have a := f.left
  have z : 2*(m-2) < gateStart m p+2*s-2-(m-2)-2 := by omega
  apply ((R.left (by omega) z).mp a).1
  rw [show gateStart m p+2*s-2-(m-2)-2=(m-3)*p+2*(s-2)-(m-3) by omega]
  exact g

theorem EdgeZone.flatTrace (Q : EdgeZone L m p) (R : Laws L)
    (B : Back L (m-1) p) (fit : 2*s<m) (one : flat L m p s) :
    ∃ x, 2≤x ∧ x≤s ∧ 2*x≤p+2 ∧ witnessRow L m p (x-2) ∧ spike (control L m p) x ∧
      quiet (control L m p) x s := by
  induction s using Nat.strongRecOn with
  | ind j ih =>
    have two : 2≤j := by
      by_cases zero : j=0
      · subst j;exact False.elim (Q.noFirst R one)
      by_cases next : j=1
      · subst j;exact False.elim (Q.noOne R B one)
      omega
    by_cases prev : flat L m p (j-1)
    · obtain ⟨x,l,u,hi,paid,pin,off⟩ := ih (j-1) (by omega) (by omega) prev
      refine ⟨x,l,by omega,hi,paid,pin,?_⟩
      intro r a b
      by_cases e : r=j
      · rw [e];exact Q.forbidden R one
      exact off r a (by omega)
    have ⟨sp,up⟩ := Q.isolated R two fit prev one
    refine ⟨j,two,Nat.le_refl _,up,Q.witness R two fit prev one,sp,?_⟩
    intro r a b
    rw [show r=j by omega]
    exact sp.2.2

def gateEnd (m p : Nat) := m*(p+1)
def marked (L : Field) (m p : Nat) : Word :=
  fun s => D L m (gateEnd m p+2*s-1)

structure Bridge (L : Field) (m p : Nat) : Prop extends EdgeZone L m p where
  earlier : Back L (m-1) p
  off : ∀ j, gateEnd m p<j → j%2=0 → ¬E L m j

theorem Bridge.odd (Q : Bridge L m p) : gateEnd m p%2=1 := by
  have e := Q.toEdgeZone.parity
  have h := Q.toEdgeZone.space
  unfold gateEnd;rw [Nat.mul_succ];omega

theorem Bridge.signal (Q : Bridge L m p) (R : Laws L)
    (pos : 1≤s) (hit : marked L m p s) : control L m p s := by
  obtain ⟨hm,om,bg,_,u⟩ := Q.toEdgeZone.space
  have q := Q.toEdgeZone.mp
  have w := Q.idx
  have odd := Q.odd
  have height : gateEnd m p=m*p+m := Nat.mul_succ _ _
  have a := evenOn (Q.north (gateEnd m p+2*s-1) (by omega)) (by omega) (by omega)
  have bad := ((R.right (by omega : 2≤m) (by omega : 2*m<gateEnd m p+2*s-1)).mp hit).1
  have h : H L (m-1) (gateEnd m p+2*s-1) :=
    Classical.byContradiction fun no => bad (a.2.2.mpr no)
  unfold control
  rw [show m*p+2*s=gateEnd m p+2*s-1-(m-1) by omega]
  exact Classical.byContradiction fun no => (a.2.1.mp h).2 (a.1.mpr no)

theorem Bridge.prev (Q : Bridge L m p) (R : Laws L) (lo : 2≤s) (hit : marked L m p s) :
    marked L m p (s-1) ∨ flat L m p (s-1) := by
  obtain ⟨hm,om,bg,_,u⟩ := Q.toEdgeZone.space
  have q := Q.toEdgeZone.mp
  have w := Q.idx
  have odd := Q.odd
  have height : gateEnd m p=m*p+m := Nat.mul_succ _ _
  let j := gateEnd m p+2*s-2
  have high : (m-2)*p+1≤j := by unfold j;omega
  have oj : j%2=1 := by unfold j;omega
  have north := evenOff (Q.north _ high) (by omega) oj
  have no : ¬D L m j :=
    ((R.right (by omega : 2≤m) (by omega : 2*m<gateEnd m p+2*s-1)).mp hit).2.1
  apply Classical.byContradiction
  intro neither
  apply no
  apply (R.right (by omega) (by omega)).mpr
  refine ⟨north.2.1,?_,?_⟩
  · rw [show j-1=gateEnd m p+2*(s-1)-1 by unfold j;omega]
    exact fun h => neither (.inl h)
  intro mix
  apply ((R.middle (by omega : 2≤m) (by omega : 2*m<j)).mp mix).2.2.2.2
  apply (R.left (by omega) (by omega)).mpr
  refine ⟨north.1,Q.off _ (by unfold j;omega) (by omega),?_,
    Q.toEdgeZone.block R (by unfold j;omega) (by omega)⟩
  rw [show j-m=m*p+2*(s-1) by unfold j;omega]
  exact fun h => neither (.inr h)

#print axioms EdgeZone.witness
#print axioms EdgeZone.flatTrace
#print axioms Bridge.signal
#print axioms Bridge.prev
end BCert.Advance.Fast
