import GapDescent

/-! Remove the mixed correction at the far seam. This yields a
bound with only ordinary rises and projected descents. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}
open Classical BCert.Window
noncomputable section

def first (p : Field) (i y : Nat) :=
  p.E (i-2) (y+i) ∨ p.E (i-1) (y+1)
def second (p : Field) (i y : Nat) :=
  ((y+i-1)/(i-1))%2 ≠ 1 ∨ Z p (i-2) (y+i-1)

def store (p : Field) (i y : Nat) :=
  bank p i y ∨ (north p i y ∧ ¬second p i y)

def motion (p : Field) (i y : Nat) :=
  (¬first p i y ∧ first p i (y+2)) ∨
  (odd p i y ∧ ¬odd p i (y+2)) ∨
  (second p i y ∧ ¬second p i (y+2))

theorem release (l : Laws p) (b : Band i y) (s : second p i y) :
    ¬p.H (i-1) (y+i-1) := by
  have := b.row
  have := b.room
  intro m
  rcases s with h|h
  · exact h ((l.h (by omega) (by omega)).mp m).1
  exact unmix l (by omega : 2 ≤ i-1) (by omega : i-1<y+i-1) h m

/-- If the northern bit is one just after a zero of the second
projection, that projection must just have fallen. -/
theorem lateDrop (l : Laws p) (d : DLaw p) (b : Band i y) (hi : 5 ≤ i)
    (n : north p i (y+2)) (s : ¬second p i (y+2)) :
    second p i y := by
  have := b.room
  have z := ((l.e (i:=i-1) (j:=y+2+i) (by omega) (by omega)).mp n)
  have g : ((y+2+i-1)/(i-1))%2=1 :=
    Classical.byContradiction (fun m => s (.inl m))
  have a : ¬Z p (i-2) (y+2+i-1) := fun h => s (.inr h)
  have m : p.H (i-1) (y+i) := by
    apply Classical.byContradiction
    intro off
    rw [show y+i=y+2+i-1-1 by omega] at off
    exact z.2.2.2 ((l.h (by omega) (by omega)).mpr
      ⟨g,fun q => a (.inl q),fun q => a (.inr q),off,z.2.1⟩)
  have w : ¬Z p (i-2) (y+i) := fun h =>
    unmix l (by omega : 2 ≤ i-1) (by omega : i-1<y+i) h m
  have v := zTriple d (by omega : 3 ≤ i-2) (by omega : 2*(i-2)+2 ≤ y+i+1)
  rw [show y+2+i-1=y+i+1 by omega] at a
  rw [show y+i+1-2=y+i-1 by omega,Nat.add_sub_cancel] at v
  exact .inr (v.resolve_right (fun h => h.elim w a))

theorem reduce (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (h : allowed p i y) (k : ¬store p i y) (a : ¬incoming p i y) : motion p i y := by
  rcases (directed l b b' h a).2 with ⟨n,f,g⟩|⟨z,q,_⟩
  · by_cases t : second p i (y+2)
    · left
      refine ⟨fun j => f (j.imp id Or.inl),?_⟩
      rcases g with u|u|u
      · exact .inl u
      · exact .inr u
      exact (release l b' t u).elim
    right
    right
    exact ⟨Classical.byContradiction (fun x => k (.inr ⟨n,x⟩)),t⟩
  exact .inr (.inl ⟨z,q⟩)

#print axioms release
#print axioms lateDrop
#print axioms reduce

end
end BCert.Second.Gap
