import Windows
import GapEdge

/-! Tally a balance equation along each spatial interval and then
over any number of successive updates. The potential may change
between updates without an added constant. -/
namespace BCert.Second.Gap
open BCert.Window
noncomputable section

def ups (v : Word) (a n : Nat) := total (fun r => unit (rise v r)) a n

theorem variation (v : Word) (a n : Nat) :
    changes v a n + unit (v (a+n)) = 2*ups v a n + unit (v a) := by
  induction n with
  | zero => simp [changes,total,ups]
  | succ n ih =>
    have e : delta v (a+n) + unit (v (a+n+1)) =
        2*unit (rise v (a+n)) + unit (v (a+n)) := by
      by_cases x : v (a+n) <;> by_cases y : v (a+n+1) <;>
        simp [delta,unit,rise,x,y]
    unfold changes ups at *
    rw [total,total,←Nat.add_assoc a n 1]
    omega

structure Flow where
  plus : Nat → Nat → Nat
  minus : Nat → Nat → Nat
  waste : Nat → Nat → Nat
  margin : Nat → Nat → Nat

def Flow.step (f : Flow) (w : Nat → Word) (t r : Nat) : Prop :=
  unit (rise (w (t+1)) r) + f.margin t (r+1) + f.minus t r + f.waste t r =
    unit (rise (w t) r) + f.plus t r + f.margin t r

variable {f : Flow} {w : Nat → Word} {a n t b : Nat}

theorem tally (h : ∀ r, a ≤ r → r < a+n → f.step w t r) :
    ups (w (t+1)) a n + f.margin t (a+n) +
      total (f.minus t) a n + total (f.waste t) a n =
    ups (w t) a n + total (f.plus t) a n + f.margin t a := by
  induction n with
  | zero => simp [ups,total]
  | succ n ih =>
    have x := ih fun r lo hi => h r lo (by omega)
    have y := h (a+n) (by omega) (by omega)
    unfold Flow.step at y
    unfold ups at x ⊢
    rw [total,total,total,total,total,←Nat.add_assoc a n 1]
    omega

def Flow.rect (c : Nat → Nat → Nat) (t b a n : Nat) :=
  total (fun j => total (c j) a n) t b

def Flow.side (f : Flow) (t b r : Nat) := total (fun j => f.margin j r) t b

theorem ledger (h : ∀ j r, t ≤ j → j < t+b → a ≤ r → r < a+n → f.step w j r) :
    ups (w (t+b)) a n + f.side t b (a+n) +
      Flow.rect f.minus t b a n + Flow.rect f.waste t b a n =
    ups (w t) a n + Flow.rect f.plus t b a n + f.side t b a := by
  induction b with
  | zero => simp [Flow.rect,Flow.side,total]
  | succ b ih =>
    have x := ih fun j r lo hi => h j r lo (by omega)
    have y := tally (a:=a) (n:=n)
      (fun r lo hi => h (t+b) r (by omega) (by omega) lo hi)
    unfold Flow.rect Flow.side at x ⊢
    rw [total,total,total,total,total,←Nat.add_assoc t b 1]
    omega

#print axioms variation
#print axioms tally
#print axioms ledger
end
end BCert.Second.Gap
