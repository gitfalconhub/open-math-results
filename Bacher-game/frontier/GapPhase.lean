import GapTriple

/-! The corresponding left boundary test. A held zero whose
predecessor was high requires a projected fall on that edge. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}

def odd (p : Field) (i y : Nat) := Z p (i-1) (y-1)

def waiting (p : Field) (i y : Nat) :=
  ¬old p i y ∧ odd p i y ∧ ¬north p i (y-2)
def bank (p : Field) (i y : Nat) :=
  ¬out p i y ∧ ¬north p i y ∧ ¬waiting p i y

def allowed (p : Field) (i y : Nat) :=
  ¬north p i (y+2) ∧ (north p i y ∨
    (odd p i y ∧
      ((¬old p i y ∧ ¬north p i (y-2) ∧ old p i (y+2)) ∨
       (¬odd p i (y+2) ∧ ¬old p i (y+2) ∧
        ((¬old p i y ∧ ¬north p i (y-2)) ∨
         (¬Z p (i-1) y ∧ ¬p.E (i-1) (y+2)))))))

theorem trigger (l : Laws p) (d : DLaw p) (b : Band i y) (b' : Band i (y+2))
    (hi : 4 ≤ i) (c : out p i y) (q : bank p i (y+2)) :
    allowed p i y := by
  have := b.room
  have n := ((outRule l b).mp c).1
  have e : p.E i (y+2) := by
    apply Classical.byContradiction
    intro off
    apply q.1
    refine (outRule l b').mpr ⟨q.2.1,?_,off⟩
    rw [show y+2+i-1=y+i+1 by omega]
    intro h
    exact ((l.e (by omega) (by omega)).mp h).2.1 c
  have a := enter l b' e
  have h : ¬odd p i (y+2) := by
    intro z
    exact q.2.2 ⟨a.1,z,by rw [Nat.add_sub_cancel];exact n⟩
  have m : ¬Z p (i-1) y := a.2.resolve_left h
  have w : ¬Z p (i-1) (y+1) := h
  have o := zTriple d (by omega : 3 ≤ i-1) (by omega : 2*(i-1)+2 ≤ y+1)
  rw [show y+1-2=y-1 by omega,Nat.add_sub_cancel] at o
  exact ⟨q.2.1,.inr ⟨o.resolve_right (fun x => x.elim m w),
    .inr ⟨h,a.1,.inr ⟨m,((l.e (by omega) (by omega)).mp e).1⟩⟩⟩⟩

theorem pass (l : Laws p) (d : DLaw p) (b : Band i y) (b' : Band i (y+2))
    (hi : 4 ≤ i) (s : seam p i y)
    (c : ¬out p i y) (w : waiting p i y) (n : ¬north p i y)
    (e : out p i (y+2) ∨ bank p i (y+2)) : allowed p i y := by
  have m := e.elim (fun q => ((outRule l b').mp q).1) (fun q => q.2.1)
  refine ⟨m,.inr ⟨w.2.1,?_⟩⟩
  by_cases a : old p i (y+2)
  · exact .inl ⟨w.1,w.2.2,a⟩
  refine .inr ⟨?_,a,.inl ⟨w.1,w.2.2⟩⟩
  intro z
  rcases e with e|e
  · exact a (oddExit l d b b' hi s c e n w.2.2 w.2.1 z)
  exact e.2.2 ⟨a,z,by rw [Nat.add_sub_cancel];exact n⟩

#print axioms trigger
#print axioms pass

end BCert.Second.Gap
