import WestGate
import Completion
import BandSignals

/-!
A local prediction uses the preceding row alone. Moving one column
west costs one unit. Moving to the same column in the preceding
quotient costs nothing. At zero budget the free vertical moves can
still reveal the answer.
-/
namespace BCert.Second.Trace
open Classical BCert.Window
noncomputable section

structure Bits where
  no : Prop
  yes : Prop

def Fits (x : Bits) (e : Prop) : Prop := (x.no → ¬e) ∧ (x.yes → e)

def blank : Bits := ⟨False,False⟩
def kill : Bits := ⟨True,False⟩
def blend (afford : Prop) (l z : Bits) : Bits :=
  ⟨(afford ∧ l.yes) ∨ z.yes, afford ∧ l.no ∧ z.no⟩

def step (p : Field) (i j : Nat) := if openH p i (j-1) then 2 else 1

variable {p q : Field} {i j w b : Nat}

theorem step_bound (p : Field) (i j : Nat) :
    1 ≤ step p i j ∧ step p i j ≤ 2 := by unfold step;split <;> omega

theorem shift (p : Field) (i j : Nat) :
    j-step p i j = prev p i j := by unfold step prev;split <;> rfl

def scan (p : Field) (i w j : Nat) : Bits :=
  if _h : 2*i+1 ≤ j ∧ 0<i then
    if reset p i j then kill
    else blend (step p i j ≤ w)
      (scan p i (w-step p i j) (j-step p i j)) (scan p i w (j-i))
  else blank
termination_by j
decreasing_by all_goals have h := step_bound p i j;omega

theorem blend_sound {a x y e : Prop} {s t : Bits}
    (l : a → Fits s x) (z : Fits t y) (rule : e ↔ ¬x ∧ ¬y) :
    Fits (blend a s t) e := by
  constructor
  · intro h u
    rcases h with ⟨u',v⟩|v
    · exact (rule.mp u).1 ((l u').2 v)
    exact (rule.mp u).2 (z.2 v)
  · rintro ⟨h,u,v⟩
    exact rule.mpr ⟨(l h).1 u,z.1 v⟩

theorem scan_sound (l : Laws p) (d : DLaw p) (hi : 4≤i) (w j : Nat) :
    Fits (scan p i w j) (p.E i j) := by
  induction j using Nat.strongRecOn generalizing w with
  | ind j ih =>
    rw [scan]
    split
    · rename_i ok
      split
      · rename_i forced
        exact ⟨fun _ => stop l (by omega) (by omega) forced,False.elim⟩
      · rename_i live
        have h := step_bound p i j
        apply blend_sound (fun _ => ih (j-step p i j) (by omega) _) (ih (j-i) (by omega) _)
        rw [one_bit l d hi ok.1,shift]
        exact ⟨fun x => x.2,fun x => ⟨live,x⟩⟩
    exact ⟨False.elim,False.elim⟩

def marked (x : Bits) := x.no ∨ x.yes

theorem pin {x : Bits} {e : Prop} (f : Fits x e) (yes : marked x) :
    e ↔ x.yes := by
  exact ⟨fun a => Or.resolve_left yes (fun n => f.1 n a),f.2⟩

def known (p : Field) (i w t : Nat) : Word :=
  fun r => marked (scan p i w (atX i t r))

def value (p : Field) (i w t : Nat) : Word :=
  fun r => (scan p i w (atX i t r)).yes

def estimate (p : Field) (i w t a n : Nat) :=
  ceilingCost (known p i w t) (value p i w t) a n

theorem scan_bound (l : Laws p) (d : DLaw p) (hi : 4≤i) (w a n t : Nat) :
    changes (band p i t) a n ≤ estimate p i w t a n :=
  ceiling_ge (fun _ _ _ h => pin (scan_sound l d hi _ _) h)

#print axioms blend_sound
#print axioms scan_sound
#print axioms pin
#print axioms scan_bound
end
end BCert.Second.Trace
