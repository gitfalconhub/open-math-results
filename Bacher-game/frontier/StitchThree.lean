import StitchScan
namespace BCert.Stitch
open Second Window
variable {p : Field} {i v : Nat} {u : Word} {a b a' b' : Prop}

def mode (p : Field) (i v : Nat) (a b : Prop) :=
  (¬a ∧ ¬b) ∨ (a ∧ ¬b) ∨ (b ∧ (a ↔ doubleZero p i (v+i)))

/-- With the input and both upper rows fixed, equality at the first
    column propagates to the rest of the tile. -/
theorem thereafter (h : scan p i v u a b 0 = scan p i v u a' b' 0) :
    scan p i v u a b = scan p i v u a' b' := by
  funext n
  induction n with
  | zero => exact h
  | succ n ih => rw [scan,scan,ih]

private theorem ordinary (z : ¬doubleZero p i (v+i)) :
    scan p i v u True True = scan p i v u True False ∨
    scan p i v u True True = scan p i v u False True := by
  by_cases h : p.E (i-1) (v-1)
  · right
    apply thereafter
    simp [scan,entrance,h]
  · left
    apply thereafter
    simp [scan,quiet,priorH,west,entrance,h,z]

private theorem double (z : doubleZero p i (v+i)) (c : Z p i (v+i)) :
    scan p i v u False True = scan p i v u False False ∨
    scan p i v u False True = scan p i v u True True := by
  by_cases h : ¬p.E (i-1) v ∧ ¬u 0
  · left
    apply thereafter
    simp [scan,make,closed,entrance,h.1,h.2,c]
  · right
    apply thereafter
    have e : ∀ t, ¬closed p i v (u 0) t := fun t k => h ⟨k.1,k.2.2⟩
    simp [scan,make,e,quiet,z,c]

theorem three (d : DLaws p) (hi : 4≤i) (hv : 2*i+2≤v) (u : Word)
    (a b : Prop) : ∃ x y : Prop, mode p i v x y ∧
      scan p i v u a b = scan p i v u x y := by
  by_cases y : b
  · rw [eq_true y]
    by_cases z : doubleZero p i (v+i)
    · by_cases x : a
      · exact ⟨a,True,Or.inr (Or.inr ⟨trivial,iff_of_true x z⟩),rfl⟩
      · rw [eq_false x]
        rcases double (u:=u) z (triple d hi (by omega) z.1 z.2) with h|h
        · exact ⟨False,False,by simp [mode],h⟩
        · exact ⟨True,True,by simp [mode,z],h⟩
    · by_cases x : a
      · rw [eq_true x]
        rcases ordinary (u:=u) z with h|h
        · exact ⟨True,False,by simp [mode],h⟩
        · exact ⟨False,True,by simp [mode,z],h⟩
      · exact ⟨a,True,Or.inr (Or.inr ⟨trivial,iff_of_false x z⟩),rfl⟩
  · exact ⟨a,b,by by_cases x : a <;> simp [mode,x,y],rfl⟩

theorem single (h : p.E (i-1) (v-1)) (t : p.E (i-1) (v+i-1))
    (z : ¬doubleZero p i (v+i)) :
    scan p i v u a b = scan p i v u a' b' := by
  apply thereafter
  simp [scan,quiet,priorH,west,entrance,h,t,z]

#print axioms thereafter
#print axioms three
#print axioms single
end BCert.Stitch
