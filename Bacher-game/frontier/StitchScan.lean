import StitchInput
import Windows

namespace BCert.Stitch
open Second Window

/- An unbounded input word is convenient for indexing. Only the part
   through offset w is used in the first w+1 outputs. -/
structure Slot where
  lower : Prop
  top : Prop
  side : Prop

def closed (p : Field) (i x : Nat) (u left : Prop) :=
  ¬p.E (i-1) x ∧ ¬left ∧ ¬u

def make (p : Field) (i x : Nat) (mid empty prevH : Prop) : Slot :=
  let next := ¬p.E (i-1) (x+i) ∧ empty ∧ ¬mid
  ⟨mid,next,¬Z p i (x+i) ∧ ¬prevH ∧ ¬next⟩

def entrance (p : Field) (i v : Nat) (left : Prop) :=
  left ∧ ¬p.E (i-1) (v-1)

def scan (p : Field) (i v : Nat) (u : Word) (left sw : Prop) : Nat → Slot
  | 0 =>
    let c := entrance p i v left
    make p i v (closed p i v (u 0) c)
      (quiet p i (v+i) c sw) (priorH p i (v+i) c sw)
  | j+1 =>
    let x := v+(j+1)
    let a := scan p i v u left sw j
    make p i x (closed p i x (u (j+1)) a.lower)
      (¬a.top ∧ ¬a.side) a.side

structure Band (i v w : Nat) : Prop where
  size : 4≤i
  start : 2*i+2≤v
  previous : ((v+i-1)/i)%2=1
  shut : ∀ j, j≤w → ((v+j-1)/i)%2=0
  live : ∀ j, j≤w → ((v+j+i)/i)%2=1

def Correct (p : Field) (i x : Nat) (s : Slot) :=
  (s.lower ↔ p.E i x) ∧ (s.top ↔ p.E i (x+i)) ∧ (s.side ↔ p.H i (x+i))

variable {p : Field} {i v x w j : Nat} {u : Word}

theorem cell (l : Laws p) (hi : 4≤i) (hx : 2*i+2≤x)
    (shut : ((x-1)/i)%2=0) (live : ((x+i)/i)%2=1)
    {old left empty z : Prop}
    (a : old ↔ p.E i (x-i)) (b : left ↔ p.E i (x-1))
    (c : empty ↔ ¬p.E i (x+i-1) ∧ ¬p.H i (x+i-1))
    (d : ¬Z p i (x+i) → (z ↔ p.H i (x+i-1))) :
    Correct p i x (make p i x (closed p i x old left) empty z) := by
  have m : closed p i x old left ↔ p.E i x := by
    rw [closed,a,b,l.e (by omega : 2≤i) (by omega : i<x)]
    simp [l.ban (by omega) shut]
  have n : (¬p.E (i-1) (x+i) ∧ empty ∧ ¬closed p i x old left) ↔ p.E i (x+i) := by
    rw [c,m,l.e (by omega : 2≤i) (by omega : i<x+i),Nat.add_sub_cancel]
    grind
  refine ⟨m,n,?_⟩
  simp only [make,n,mixed l (by omega : 3≤i) (by omega : i<x+i) live]
  grind

theorem enter (l : Laws p) (h : Band i v w) :
    entrance p i v (p.E i (v-1)) ↔ p.E i (v-1) := by
  have := h.size
  have := h.start
  exact ⟨And.left,fun a => ⟨a,((l.e (by omega) (by omega)).mp a).1⟩⟩

/-- The two choices at the left edge drive every column. -/
theorem sound (l : Laws p) (d : DLaws p) (h : Band i v w)
    (input : ∀ a, a≤w → (u a ↔ p.E i (v+a-i))) (le : j≤w) :
    Correct p i (v+j)
      (scan p i v u (p.E i (v-1)) (pick p i (v+i)) j) := by
  have hi := h.size
  have hx := h.start
  induction j with
  | zero =>
    rw [scan,Nat.add_zero]
    apply cell l hi hx (h.shut 0 le) (h.live 0 le) (input 0 le) (enter l h)
    · rw [propext (enter l h),show v-1=v+i-1-i by omega]
      exact readQuiet l (by omega) (by omega) h.previous
    · rw [propext (enter l h),show v-1=v+i-1-i by omega]
      exact readH l d hi (by omega) h.previous
  | succ j ih =>
    obtain ⟨m,n,b⟩ := ih (by omega)
    rw [scan]
    apply cell l hi (by omega) (h.shut _ le) (h.live _ le) (input _ le)
    · rw [show v+j.succ-1=v+j by omega]
      exact m
    · rw [show v+j.succ+i-1=v+j+i by omega]
      exact and_congr (not_congr n) (not_congr b)
    · intro _
      rw [show v+j.succ+i-1=v+j+i by omega]
      exact b

#print axioms cell
#print axioms sound
end BCert.Stitch
