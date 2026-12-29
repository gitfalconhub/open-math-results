import DropPermit

/-!
At a positive even offset in the open band, bound both signs of the
next ordinary sample. Terms involving the new word only use the site
immediately to the west. All gate and pulse tests use row i-1.
-/
namespace BCert.Second.Falling
open Gap
variable {p : Field} {i y : Nat}

/-- A possible activation when the old bit is zero. -/
def activate (p : Field) (i y : Nat) :=
  p.E (i-1) y ∨ ¬odd p i y ∨ westDoor p i y

/-- U and V stand for possible ones at the old and western sites. -/
def upper (p : Field) (i y : Nat) (U V : Prop) :=
  ¬north p i y ∧ (V ∨ p.E (i-1) (y+i-1) ∨ westDoor p i y) ∧
    (U ∨ activate p i y)

/-- N and M stand for possible zeros at the old and western sites. -/
def lower (p : Field) (i y : Nat) (N M : Prop) :=
  north p i y ∨ (¬p.E (i-1) y ∧ Gap.phase p i y ∧ N) ∨
    (¬p.E (i-1) (y+i-1) ∧ M)

theorem activates (l : Laws p) (b : Band i y) (gate : ((y-2)/i)%2=1)
    (on : out p i y) (was : ¬old p i y) : activate p i y := by
  have := b.row
  have := b.room
  by_cases n : p.E (i-1) y
  · exact .inl n
  right
  by_cases z : odd p i y
  · right
    apply door l b gate
    apply Classical.byContradiction
    intro q
    exact ((outRule l b).mp on).2.2 ((l.e (by omega) (by omega)).mpr
      ⟨n,q,was,unmix l (by omega) (by omega) z⟩)
  exact .inl z

theorem upper_ok {U V : Prop} (l : Laws p) (b : Band i y) (gate : ((y-2)/i)%2=1)
    (prior : old p i y → U) (west : out p i (y-2) → V) (on : out p i y) :
    upper p i y U V := by
  have := b.row
  have := b.room
  have v := (outRule l b).mp on
  refine ⟨v.1,?_,?_⟩
  · by_cases w : out p i (y-2)
    · exact .inl (west w)
    right
    by_cases n : p.E (i-1) (y+i-1)
    · exact .inl n
    right
    apply door l b gate
    apply Classical.byContradiction
    intro h
    apply v.2.1
    rw [l.e (by omega) (by omega),show y+i-1-i=y-1 by omega,
        show y+i-1-1=y-2+i by omega]
    have skip : ((y-2+i)/i)%2=0 := by
      rw [Nat.add_div_right _ (by omega)]
      omega
    exact ⟨n,w,h,l.ban (by omega) skip⟩
  by_cases h : old p i y
  · exact .inl (prior h)
  exact .inr (activates l b gate on h)

theorem lower_ok {N M : Prop} (l : Laws p) (b : Band i y)
    (prior : ¬old p i y → N) (west : ¬out p i (y-2) → M) (off : ¬out p i y) :
    lower p i y N M := by
  have := b.row
  have := b.room
  by_cases n : north p i y
  · exact .inl n
  right
  by_cases q : p.E i y
  · have t := enter l b q
    exact .inl ⟨((l.e (by omega) (by omega)).mp q).1,t.2,prior t.1⟩
  have w : p.E i (y+i-1) :=
    Classical.byContradiction (fun h => off ((outRule l b).mpr ⟨n,h,q⟩))
  have e := (l.e (by omega) (by omega)).mp w
  rw [show y+i-1-1=y-2+i by omega] at e
  exact .inr ⟨e.1,west e.2.1⟩

/-- When the old bit to the right is high, a drop requires a
northern one to the right. -/
theorem right_high (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (on : out p i y) (off : ¬out p i (y+2)) (prev : old p i (y+2)) :
    north p i (y+2) :=
  Classical.byContradiction (fun h => (enter l b' (middle_one l b b' on off h)).1 prev)

#print axioms activates
#print axioms upper_ok
#print axioms lower_ok
#print axioms right_high
end BCert.Second.Falling
