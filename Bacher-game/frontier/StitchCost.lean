import StitchRefine
namespace BCert.Stitch
open Second Window

/-- Zero means the endpoint is unavailable. A positive value bounds
    one plus the cumulative number of changes up to that endpoint. -/
abbrev Price := Prop → Nat

def Test (p : Field) (i T a n : Nat) (q r : Price) :=
  ∃ t m, t+m+1=T ∧ ∀ f, Reading p i a n t m f →
    0<q (f a) → q (f a) + changes f a n ≤ r (f (a+n))

/-- Every tile may choose its own width and starting time. -/
inductive Chain (p : Field) (i T : Nat) : Nat → Nat → Price → Price → Prop where
  | empty (a q) : Chain p i T a 0 q q
  | push {a n b q r s} : Chain p i T a n q r → Test p i T (a+n) b r s →
      Chain p i T a (n+b) q s

def Limit (p : Field) (i T a n B : Nat) :=
  ∃ r, Chain p i T a n (fun _ => 1) r ∧ ∀ b, r b≤B+1

variable {p : Field} {i T a n B : Nat} {q r : Price}

theorem paid (l : Laws p) (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (hn : 2*(a+n)<i) (h : Test p i T a n q r)
    (pos : 0<q (readout p i T a)) :
    q (readout p i T a) + changes (readout p i T) a n ≤ r (readout p i T (a+n)) := by
  obtain ⟨t,m,rfl,f⟩ := h
  exact f _ (covered l d hi ha hn t m) pos

theorem join (l : Laws p) (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (hn : 2*(a+n)<i) (h : Chain p i T a n q r)
    (pos : 0<q (readout p i T a)) :
    q (readout p i T a) + changes (readout p i T) a n ≤ r (readout p i T (a+n)) := by
  induction h with
  | empty => exact Nat.le_refl _
  | @push n b q r s _ pass ih =>
    have prev := ih (by omega) pos
    have next := paid l d hi (by omega) (by omega) pass (by omega)
    unfold changes at *
    rw [splitCost (by omega : n≤n+b),Nat.add_sub_cancel_left,← Nat.add_assoc,← Nat.add_assoc a n b]
    exact Nat.le_trans (Nat.add_le_add_right prev _) next

theorem upper (l : Laws p) (d : DLaws p) (hi : 4≤i) (ha : 1≤a)
    (hn : 2*(a+n)<i) (h : Limit p i T a n B) :
    changes (readout p i T) a n ≤ B := by
  obtain ⟨r,A,C⟩ := h
  have x : 1 + changes (readout p i T) a n ≤ B+1 :=
    Nat.le_trans (join l d hi ha hn A (by decide)) (C _)
  omega

#print axioms paid
#print axioms join
#print axioms upper
end BCert.Stitch
