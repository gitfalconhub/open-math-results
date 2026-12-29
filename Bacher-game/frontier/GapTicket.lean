import GapExit

/-! A potential kept at the two endpoints avoids an unconditional
unit cost on each update. The test in ticket reads only the old
even sample and the two preceding rows. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}

def clean (p : Field) (i y : Nat) :=
  Z p (i-1) (y-1) ∧ ¬Z p (i-1) y ∧ Z p (i-1) (y+1)

def ticket (p : Field) (i y : Nat) :=
  ¬north p i (y+2) ∧ (north p i y ∨ ready p i y) ∧
    (clean p i y → old p i (y+2))

theorem cause (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (c : ¬out p i y) (no : ¬held p i y)
    (e : out p i (y+2) ∨ held p i (y+2)) : ticket p i y := by
  refine ⟨?_,?_,?_⟩
  · exact e.elim (fun h => ((outRule l b').mp h).1) (fun h => h.2.1)
  · by_cases n : north p i y
    · exact .inl n
    right
    apply Classical.byContradiction
    exact fun r => no ⟨c,n,r⟩
  · rintro ⟨z,w,q⟩
    rcases e with h|h
    · exact exit l b b' c h z w q
    apply Classical.byContradiction
    intro a
    exact h.2.2 ⟨a,.inl q⟩

def defect (p : Field) (i y : Nat) :=
  (¬Z p (i-1) (y-2) ∧ ¬Z p (i-1) (y-1)) ∨
  (Z p (i-1) (y-1) ∧ ¬Z p (i-1) (y+1)) ∨
  (Z p (i-1) (y-1) ∧ Z p (i-1) y ∧ Z p (i-1) (y+1))

def incoming (p : Field) (i y : Nat) := ¬old p i y ∧ old p i (y+2)

/-- When the old word does not rise, an available ticket needs a
northern drop (itself a rise of source) or a directional defect
over two consecutive old zeros. Both requirements may apply. -/
theorem explain (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (t : ticket p i y) (no : ¬incoming p i y) :
    (north p i y ∧ ¬source p i y ∧ source p i (y+2)) ∨
    (¬old p i y ∧ ¬old p i (y+2) ∧ defect p i y) := by
  rcases t.2.1 with n|r
  · left
    refine ⟨n,((northRule l b).mp n).1,?_⟩
    apply Classical.byContradiction
    exact fun h => t.1 (sustain l b b' n h)
  have a : ¬old p i (y+2) := fun h => no ⟨r.1,h⟩
  right
  refine ⟨r.1,a,?_⟩
  by_cases z : Z p (i-1) (y-1)
  · by_cases q : Z p (i-1) (y+1)
    · right
      right
      refine ⟨z,?_,q⟩
      apply Classical.byContradiction
      exact fun h => a (t.2.2 ⟨z,h,q⟩)
    exact .inr (.inl ⟨z,q⟩)
  exact .inl ⟨r.2.resolve_left z,z⟩

#print axioms cause
#print axioms explain

end BCert.Second.Gap
