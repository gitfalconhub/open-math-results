import Precursor

/-! Local coordinates for comparing consecutive even samples.
The middle column is y. The input is at y-i and the output at y+i.
The northern mixed bit is retained even far to the right. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}

structure Band (i y : Nat) : Prop where
  row : 3 ≤ i
  room : 3*i < y
  lo : ((y-1)/i)%2=1
  mid : (y/i)%2=1
  hi : ((y+i-1)/i)%2=0
  top : ((y+i)/i)%2=0

def old (p : Field) (i y : Nat) := p.E i (y-i)
def out (p : Field) (i y : Nat) := p.E i (y+i)
def north (p : Field) (i y : Nat) := p.E (i-1) (y+i)
def source (p : Field) (i y : Nat) :=
  p.E (i-2) (y+i) ∨ p.E (i-1) (y+1) ∨ p.H (i-1) (y+i-1)
def phase (p : Field) (i y : Nat) := Z p (i-1) (y-1) ∨ ¬Z p (i-1) (y-2)
def ready (p : Field) (i y : Nat) := ¬old p i y ∧ phase p i y
def held (p : Field) (i y : Nat) :=
  ¬out p i y ∧ ¬north p i y ∧ ¬ready p i y

theorem outRule (l : Laws p) (b : Band i y) :
    out p i y ↔ ¬north p i y ∧ ¬p.E i (y+i-1) ∧ ¬p.E i y := by
  have := b.row
  have := b.room
  unfold out north
  rw [l.e (by omega) (by omega),Nat.add_sub_cancel]
  exact ⟨fun t => ⟨t.1,t.2.1,t.2.2.1⟩,
    fun t => ⟨t.1,t.2.1,t.2.2,l.ban (by omega) b.hi⟩⟩

theorem northRule (l : Laws p) (b : Band i y) :
    north p i y ↔ ¬source p i y ∧ ¬p.E (i-1) (y+i-1) := by
  have := b.row
  have := b.room
  unfold north source
  rw [l.e (by omega) (by omega),show y+i-(i-1)=y+1 by omega]
  constructor
  · rintro ⟨a,d,e,f⟩
    exact ⟨fun t => t.elim a (fun u => u.elim e f),d⟩
  rintro ⟨a,d⟩
  exact ⟨fun h => a (.inl h),d,fun h => a (.inr (.inl h)),fun h => a (.inr (.inr h))⟩

theorem unmix (l : Laws p) (hi : 2 ≤ i) (hy : i<y)
    (h : Z p (i-1) y) : ¬p.H i y := by
  intro q
  have w := (l.h hi hy).mp q
  exact h.elim w.2.1 w.2.2.1

theorem enter (l : Laws p) (b : Band i y) (e : p.E i y) : ready p i y := by
  have := b.row
  have := b.room
  have z := (l.e (by omega) (by omega)).mp e
  refine ⟨z.2.2.1,?_⟩
  by_cases q : Z p (i-1) (y-1)
  · exact .inl q
  right
  intro g
  have m := unmix l (by omega : 2 ≤ i) (by omega : i<y-2) g
  exact z.2.2.2 ((l.h (by omega) (by omega)).mpr
    ⟨b.lo,fun d => q (.inl d),fun h => q (.inr h),m,z.2.1⟩)

theorem heldForces (l : Laws p) (b : Band i y) (e : held p i y) :
    ¬out p i (y-2) ∧ source p i y := by
  have := b.row
  have := b.room
  have w : p.E i (y+i-1) := by
    apply Classical.byContradiction
    intro h
    exact e.1 ((outRule l b).mpr ⟨e.2.1,h,fun z => e.2.2 (enter l b z)⟩)
  have h := (l.e (by omega) (by omega)).mp w
  constructor
  · unfold out
    rw [show y-2+i=y+i-1-1 by omega]
    exact h.2.1
  apply Classical.byContradiction
  intro s
  exact e.2.1 ((northRule l b).mpr ⟨s,h.1⟩)

#print axioms enter
#print axioms heldForces

end BCert.Second.Gap
