import Windows
import GapFilter

/-! A one-bit potential, together with exact accounting of unused edges. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}
open Classical BCert.Window
noncomputable section

def unit (P : Prop) : Nat := if P then 1 else 0

def rise (v : Word) (t : Nat) : Prop := ¬v t ∧ v (t+1)

def extra (p : Field) (i y : Nat) :=
  possible p i y ∧ ¬incoming p i y
def lost (p : Field) (i y : Nat) :=
  incoming p i y ∧ ¬possible p i y
def unused (p : Field) (i y : Nat) :=
  (possible p i y ∨ held p i y) ∧
    (out p i y ∨ ¬(out p i (y+2) ∨ held p i (y+2)))

theorem balance (x y : Prop) :
    unit x + unit (y ∧ ¬x) = unit y + unit (x ∧ ¬y) := by
  by_cases a : x <;> by_cases b : y <;> simp [unit,a,b]

theorem edge (l : Laws p) (b : Band i y) (b' : Band i (y+2)) :
    unit (¬out p i y ∧ out p i (y+2)) + unit (held p i (y+2)) +
      unit (lost p i y) + unit (unused p i y) =
    unit (incoming p i y) + unit (extra p i y) + unit (held p i y) := by
  have eq : unit (possible p i y) + unit (lost p i y) =
      unit (incoming p i y) + unit (extra p i y) := balance _ _
  rw [←eq]
  have disj (t : possible p i y) (z : held p i y) : False :=
    t.2.1.elim z.2.1 z.2.2
  have pay : (¬out p i y ∧ out p i (y+2)) ∨ held p i (y+2) →
      possible p i y ∨ held p i y := by
    intro h
    by_cases d : held p i y
    · exact .inr d
    left
    rcases h with ⟨c,q⟩|q
    · exact filter l b b' c d (.inl q)
    have q' := (heldForces l b' q).1
    rw [Nat.add_sub_cancel] at q'
    exact filter l b b' q' d (.inr q)
  have shift : held p i (y+2) → ¬out p i y := by
    intro h
    have q := (heldForces l b' h).1
    rwa [Nat.add_sub_cancel] at q
  have clash : held p i (y+2) → ¬out p i (y+2) := fun h => h.1
  unfold unused unit
  grind

#print axioms edge

end
end BCert.Second.Gap
