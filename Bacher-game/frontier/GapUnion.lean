import GapProjection

/-! At most one event is charged to a spatial edge at each
update, even where the projected fall tests overlap. -/
namespace BCert.Second.Gap
variable {p : Field} {i y : Nat}
open Classical BCert.Window
noncomputable section

def fee (p : Field) (i y : Nat) :=
  motion p i y ∧ ¬incoming p i y

theorem single (l : Laws p) (d : DLaw p) (b : Band i y) (b' : Band i (y+2))
    (hi : 5 ≤ i) (s : seam p i y) :
    unit (¬out p i y ∧ out p i (y+2)) + unit (store p i (y+2)) ≤
      unit (incoming p i y) + unit (fee p i y) + unit (store p i y) := by
  have clash (k : store p i (y+2)) : ¬out p i (y+2) := by
    intro e
    exact k.elim (fun z => z.1 e) (fun r => ((outRule l b').mp e).1 r.1)
  have h (q : (¬out p i y ∧ out p i (y+2)) ∨ store p i (y+2))
      (k : ¬store p i y) (a : ¬incoming p i y) : fee p i y := by
    refine ⟨?_,a⟩
    have use (e : event p i y) : motion p i y :=
      reduce l b b' ((descent l d b b' (by omega) s e).resolve_left
        (fun z => k (.inl z))) k a
    rcases q with e|e|⟨n,f⟩
    · exact use (.inl e)
    · exact use (.inr e)
    exact .inr (.inr ⟨lateDrop l d b hi n f,f⟩)
  unfold unit
  grind

#print axioms single

end
end BCert.Second.Gap
