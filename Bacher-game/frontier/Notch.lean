import FlowBand

/-!
In a 101 triple the middle zero is exposed by the left one.
The right one then excludes a north blocker at the intermediate time.
Two overlapping triples expose a second such blocker.
-/
namespace BCert.Second.Trace

variable {p : Field} {i x : Nat}

structure Notch (p : Field) (i x : Nat) : Prop where
  left : p.E i (x+i-4)
  hole : ¬p.E i (x+i-2)
  right : p.E i (x+i)

structure TraceBack (p : Field) (i x : Nat) : Prop where
  mid : p.E i (x-2)
  dark : ¬p.E i (x-i-2)
  blocked : ¬p.E i (x-1)
  north : ¬p.E (i-1) x
  oldOrMixed : p.E i (x-i) ∨ p.H i (x-1)

theorem hole_lag (l : Laws p) (hi : 6≤i) (hx : 2*i+6≤x)
    (b : ((x+i-3)/i)%2=0) (g : Notch p i x)
    (free : ¬p.E (i-1) (x+i-2)) : p.E i (x-2) := by
  have west : ¬p.E i (x+i-3) := by
    intro u
    exact ((l.e (by omega) (by omega)).mp u).2.1 g.left
  apply Classical.byContradiction
  intro miss
  apply g.hole
  apply (l.e (by omega) (by omega)).mpr
  rw [show x+i-2-i=x-2 by omega]
  exact ⟨free,west,miss,l.ban (by omega) b⟩

theorem notch_lift (l : Laws p) (hi : 6≤i) (hx : 2*i+6≤x)
    (b : ((x+i-3)/i)%2=0) (c : ((x+i-2)/i)%2=0) (g : Notch p i x)
    (free : ¬p.E (i-1) (x+i-2)) : TraceBack p i x := by
  have mid := hole_lag l hi hx b g free
  have dark := ((l.e (by omega) (by omega)).mp mid).2.2.1
  rw [show x-2-i=x-i-2 by omega] at dark
  have kill : ¬p.E i (x-1) := fun z => ((l.e (by omega) (by omega)).mp z).2.1 mid
  have yes := (l.e (by omega) (by omega)).mp g.right
  have lag := yes.2.2.1
  rw [Nat.add_sub_cancel] at lag
  have high : p.E (i-1) (x+i-1) := by
    apply Classical.byContradiction
    intro no
    apply yes.2.1
    apply (l.e (by omega) (by omega)).mpr
    rw [show x+i-1-i=x-1 by omega]
    exact ⟨no,g.hole,kill,l.ban (by omega) c⟩
  have z := ((l.e (by omega) (by omega)).mp high).2.2.1
  rw [show x+i-1-(i-1)=x by omega] at z
  refine ⟨mid,dark,kill,z,?_⟩
  apply Classical.byContradiction
  intro none
  exact lag ((l.e (by omega) (by omega)).mpr
    ⟨z,kill,fun h => none (.inl h),fun h => none (.inr h)⟩)

theorem crossing (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+6≤x)
    (odd : ((x-3)/i)%2=1)
    (mid : p.E i (x-2)) (h : p.H i (x-1))
    (a : ¬p.D (i-2) (x-1)) (b : ¬p.D (i-2) (x-3)) :
    p.H (i-1) (x-3) := by
  have z := ((gate l (by omega) (by omega)).mp h).1.2
  have dm : p.D (i-1) (x-2) := by
    apply Classical.byContradiction
    intro no
    apply z
    exact .inl ((d (by omega) (by omega)).mpr ⟨a,no,fun v => z (.inr v)⟩)
  have prev : ¬p.D (i-1) (x-3) := ((d (by omega) (by omega)).mp dm).2.1
  apply Classical.byContradiction
  intro off
  have at4 : p.D (i-1) (x-4) := by
    apply Classical.byContradiction
    intro no
    exact prev ((d (by omega) (by omega)).mpr ⟨b,no,off⟩)
  have es := (l.e (by omega) (by omega)).mp mid
  apply es.2.2.2
  exact (l.h (by omega) (by omega)).mpr
    ⟨odd,prev,off,fun u => ((l.h (by omega) (by omega)).mp u).2.1 at4,es.2.1⟩

theorem mixed_parent (l : Laws p) (hi : 6≤i) (hx : 2*i+6≤x)
    (h : p.H (i-1) (x-3)) (west : ¬p.E (i-1) (x-4))
    (north : ¬p.E (i-2) (x-3)) : p.E (i-1) (x-i-2) := by
  have z := (gate l (by omega) (by omega)).mp h
  apply Classical.byContradiction
  intro no
  apply z.2.2
  apply (l.e (by omega) (by omega)).mpr
  rw [show x-3-(i-1)=x-i-2 by omega]
  exact ⟨north,west,no,z.2.1⟩

#print axioms hole_lag
#print axioms notch_lift
#print axioms crossing
#print axioms mixed_parent
end BCert.Second.Trace
