import ReadStrip
import PinParity

/-!
The budget can be increased sitewise. A larger budget never
invalidates an answer already obtained. The optimum count of
changes therefore cannot grow when more columns are read.
-/
namespace BCert.Second.Trace
open Classical BCert.Window
noncomputable section

def Refines (b c : Bits) := (b.no → c.no) ∧ (b.yes → c.yes)
variable {p : Field} {i j w v a n t : Nat}

theorem refine_blend {b c x y : Bits} {f g : Prop}
    (mon : f → g) (left : f → Refines b c) (lag : Refines x y) :
    Refines (blend f b x) (blend g c y) := by
  constructor
  · rintro (⟨u,k⟩|k)
    · exact .inl ⟨mon u,(left u).2 k⟩
    · exact .inr (lag.2 k)
  rintro ⟨u,v,z⟩
  exact ⟨mon u,(left u).1 v,lag.1 z⟩

theorem increase (le : w ≤ v) :
    Refines (scan p i w j) (scan p i v j) := by
  induction j using Nat.strongRecOn generalizing w v with
  | ind j ih =>
    unfold scan
    split
    · rename_i high
      split
      · exact ⟨id,id⟩
      have size := step_bound p i j
      apply refine_blend (fun h => Nat.le_trans h le)
      · exact fun _ => ih _ (by omega) (by omega)
      exact ih _ (by omega) le
    exact ⟨id,id⟩

theorem preserve {x y : Bits} {e : Prop} (r : Refines x y) (f : Fits y e)
    (u : marked x) : marked y ∧ (y.yes ↔ x.yes) := by
  refine ⟨u.imp r.1 r.2, ?_, r.2⟩
  intro h
  exact Or.resolve_left u (fun n => f.1 (r.1 n) (f.2 h))

def savings (p : Field) (i w t a n : Nat) :=
  pinLoss (known p i w t) (value p i w t) a n

theorem accounting (p : Field) (i w t a n : Nat) :
    estimate p i w t a n + savings p i w t a n = n :=
  ceiling_pin _ _ _ _

theorem monotone (l : Laws p) (d : DLaw p) (hi : 4≤i) (le : w≤v) :
    estimate p i v t a n ≤ estimate p i w t a n := by
  obtain ⟨x,hx,e⟩ := ceiling_attained (known p i v t) (value p i v t) a n
  unfold estimate
  rw [← e]
  apply ceiling_ge
  intro r lo up u
  obtain ⟨m,hr⟩ := preserve (increase le) (scan_sound l d hi v (atX i t r)) u
  exact (hx r lo up m).trans hr

theorem savings_bound (l : Laws p) (d : DLaw p) (hi : 4≤i) (w a n t : Nat) :
    changes (band p i t) a n + savings p i w t a n ≤ n :=
  Nat.le_trans (Nat.add_le_add_right (scan_bound l d hi w a n t) _)
    (Nat.le_of_eq (accounting p i w t a n))

#print axioms increase
#print axioms accounting
#print axioms monotone
#print axioms savings_bound
end
end BCert.Second.Trace
