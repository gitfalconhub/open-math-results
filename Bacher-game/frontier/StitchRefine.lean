import StitchReach

namespace BCert.Stitch
open Second Window
variable {p : Field} {i a n t m : Nat} {u : Word}

theorem independent (r : Reach p i a n t m u) : free n u := by
  cases m with
  | zero => exact r
  | succ m =>
    obtain ⟨w,x,y,_,_,eq⟩ := r
    intro j lt h h'
    have z := (eq (j+1) lt).mp h'
    rw [scan] at z
    exact z.2.1.1 ((eq j (by omega)).mp h)

/-- Dropping the first update can only enlarge the possible state set. -/
theorem forget (r : Reach p i a n t (m+1) u) : Reach p i a n (t+1) m u := by
  induction m generalizing u with
  | zero => exact independent r
  | succ m ih =>
    obtain ⟨w,x,y,prev,mo,eq⟩ := r
    rw [show t+(m+1)+1=t+1+m+1 by omega] at mo eq
    exact ⟨w,x,y,ih prev,mo,eq⟩

theorem shorter (r : Reading p i a n t (m+1) u) : Reading p i a n (t+1) m u := by
  obtain ⟨w,x,y,prev,mo,eq⟩ := r
  rw [show t+(m+1)+1=t+1+m+1 by omega] at mo eq
  exact ⟨w,x,y,forget prev,mo,eq⟩

/-- All outputs through column n depend only on the input through n. -/
theorem finite {w : Word} {x y : Prop} {v : Nat}
    (h : ∀ j, j≤n → (u j ↔ w j)) :
    scan p i v u x y n = scan p i v w x y n := by
  induction n with
  | zero => rw [scan,scan,h 0 (Nat.le_refl _)]
  | succ n ih =>
    rw [scan,scan,ih (fun j l => h j (by omega)),h (n+1) (Nat.le_refl _)]

#print axioms independent
#print axioms forget
#print axioms shorter
#print axioms finite
end BCert.Stitch
