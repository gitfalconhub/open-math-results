import SecondRules

/- One two-block update. The old ordinary, intermediate and new ordinary
   columns are v-i, v and v+i. Only the new left bit is assumed lit. -/
namespace BCert.Stitch
open Second
variable {p : Field} {i v : Nat}

def Z (p : Field) (i y : Nat) := p.D (i-1) y ∨ p.H (i-1) y

structure Zone (i v : Nat) : Prop where
  size : 3 ≤ i
  far : 2*i+2 ≤ v
  left : ((v-1)/i)%2=0
  middle : (v/i)%2=0
  right : ((v+1)/i)%2=0
  before : ((v+i-1)/i)%2=1
  after : ((v+i+1)/i)%2=1

def possible (p : Field) (i v : Nat) :=
  ¬p.E (i-1) (v+i) ∧ (Z p i (v+i-2) → Z p i (v+i-1))

def seed (p : Field) (i v : Nat) := ¬p.E (i-1) (v-1)

def pass (p : Field) (i v : Nat) :=
  ¬p.E (i-1) (v+i+2) ∧ Z p i (v+i+1)

def hold (p : Field) (i v : Nat) := p.E (i-1) (v+1)

theorem allowed (l : Laws p) (z : Zone i v) (lit : p.E i (v+i)) :
    possible p i v := by
  have hi := z.size
  have hv := z.far
  obtain ⟨n,w,_,h⟩ := (l.e (by omega) (by omega)).mp lit
  refine ⟨n,fun old => Classical.byContradiction fun no => ?_⟩
  have shut : ¬p.H i (v+i-1-1) := by
    intro yes
    rw [show v+i-1-1=v+i-2 by omega] at yes
    have a := (l.h (by omega) (by omega)).mp yes
    exact old.elim a.2.1 a.2.2.1
  exact h ((l.h (by omega) (by omega)).mpr
    ⟨z.before, fun x => no (Or.inl x), fun x => no (Or.inr x), shut, w⟩)

theorem source (l : Laws p) (z : Zone i v) (lit : p.E i (v+i)) :
    p.E i (v-i) ∨ seed p i v := by
  have hi := z.size
  have hv := z.far
  have mid := ((l.e (by omega) (by omega)).mp lit).2.2.1
  rw [Nat.add_sub_cancel] at mid
  by_cases x : p.E (i-1) (v-1)
  · left
    apply Classical.byContradiction
    intro u
    exact mid ((l.e (by omega) (by omega)).mpr
      ⟨fun b => ((l.e (by omega) (by omega)).mp b).2.1 x,
       fun a => ((l.e (by omega) (by omega)).mp a).1 x,
       u, l.ban (by omega) z.left⟩)
  · exact Or.inr x

/-- With a lit left neighbor the new right bit tests only the open
    upper inputs and the intermediate bit at the right. -/
theorem right_open (l : Laws p) (z : Zone i v) (lit : p.E i (v+i)) :
    p.E i (v+i+2) ↔ pass p i v ∧ ¬p.E i (v+2) := by
  have hi := z.size
  have hv := z.far
  have west : ¬p.E i (v+i+1) := fun w => ((l.e (by omega) (by omega)).mp w).2.1 lit
  have off : ¬p.H i (v+i) := fun b => ((l.h (by omega) (by omega)).mp b).2.2.2.2 lit
  rw [l.e (by omega) (by omega),show v+i+2-1=v+i+1 by omega,
    show v+i+2-i=v+2 by omega]
  constructor
  · rintro ⟨n,_,m,h⟩
    refine ⟨⟨n,Classical.byContradiction fun no => ?_⟩,m⟩
    exact h ((l.h (by omega) (by omega)).mpr
      ⟨z.after,fun b => no (Or.inl b),fun b => no (Or.inr b),off,west⟩)
  · rintro ⟨⟨n,h⟩,m⟩
    refine ⟨n,west,m,fun b => ?_⟩
    have u := (l.h (by omega) (by omega)).mp b
    exact h.elim u.2.1 u.2.2.1

/-- A persistent left bit removes both unknown west inputs from
    the right neighbor's closed update. -/
theorem right_closed (l : Laws p) (z : Zone i v) (lit : p.E i (v+i))
    (old : p.E i (v-i)) :
    ¬p.E i (v+2) ↔ ¬hold p i v ∨ p.E i (v-i+2) := by
  have hi := z.size
  have hv := z.far
  have mid := ((l.e (by omega) (by omega)).mp lit).2.2.1
  rw [Nat.add_sub_cancel] at mid
  have odd : ¬p.E i (v+1-i) := by
    rw [show v+1-i=v-i+1 by omega]
    exact fun w => ((l.e (by omega) (by omega)).mp w).2.1 old
  have mid1 : p.E i (v+1) ↔ ¬hold p i v := by
    constructor
    · exact fun h => ((l.e (by omega) (by omega)).mp h).1
    · exact fun h => (l.e (by omega) (by omega)).mpr
        ⟨h,mid,odd,l.ban (by omega) z.middle⟩
  rw [l.e (by omega) (by omega),show v+2-1=v+1 by omega,
    show v+2-i=v-i+2 by omega]
  constructor
  · intro no
    by_cases x : hold p i v
    · right
      apply Classical.byContradiction
      exact fun a => no ⟨fun b => ((l.e (by omega) (by omega)).mp b).2.1 x,
        fun b => mid1.mp b x,a,l.ban (by omega) z.right⟩
    · exact Or.inl x
  · rintro (h|h) m
    · exact m.2.1 (mid1.mpr h)
    · exact m.2.2.1 h

theorem transfer (l : Laws p) (z : Zone i v) (lit : p.E i (v+i))
    (old : p.E i (v-i)) :
    p.E i (v+i+2) ↔ pass p i v ∧ (¬hold p i v ∨ p.E i (v-i+2)) := by
  rw [right_open l z lit,right_closed l z lit old]

#print axioms allowed
#print axioms source
#print axioms right_open
#print axioms right_closed
#print axioms transfer
end BCert.Stitch
