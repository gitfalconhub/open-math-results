import RunStep
import SecondRules

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Follow right endpoints of rises, allowing one step, a second
step in the same direction, or a shift by two columns. The bit
on the preceding row decides between the two longer steps. -/

def rise (f : Word) (t : Nat) := ¬ f (t-2) ∧ f t
def fall (f : Word) (t : Nat) := f (t-2) ∧ ¬ f t

def front (p : Field) (r t : Nat) := p.E (r-1) (t+r-2)
def old (p : Field) (r t : Nat) := p.E r (t-r-1)

def short (p : Field) (r t : Nat) :=
  ¬front p r t ∧ rise (p.E r) t

def long (p : Field) (r t : Nat) :=
  front p r t ∧ fall (p.E r) (t-1)

def carry (p : Field) (r t : Nat) :=
  ¬front p r t ∧ p.E (r-1) t ∧ old p r t ∧ old p r (t+2)

def arrives (p : Field) (r t : Nat) :=
  short p r t ∨ long p r t ∨ carry p r t

def leaves (p : Field) (r t : Nat) :=
  short p r (t-r-1) ∨ long p r (t-r+1) ∨ carry p r (t-2)

variable {p : Field} {r t : Nat}

theorem single (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t) :
    bit (arrives p r t) =
      bit (short p r t) + bit (long p r t) + bit (carry p r t) := by
  by_cases h : front p r t
  · simp [arrives,short,long,carry,bit,h]
  by_cases b : p.E (r-1) t
  · have z : ¬p.E r t := fun v => ((l.e (by omega) (by omega)).mp v).1 b
    simp [arrives,short,long,carry,bit,h,b,rise,z]
  simp [arrives,short,long,carry,bit,h,b]

theorem before (l : Laws p) (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (f : front p r t) : ¬p.E (r-1) (t-1) := by
  have a := ((l.e (by omega) (by omega)).mp f).2.2.1
  rw [show t+r-2-(r-1)=t-1 by omega] at a
  exact a

theorem shift_short (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (u : old p r t) (b : ¬ p.E (r-1) (t-3)) (v : ¬old p r (t-2)) :
    leaves p r t := by
  left
  unfold short front rise
  rw [show t-r-1+r-2=t-3 by omega,show t-r-1-2=t-2-r-1 by omega]
  exact ⟨b,v,u⟩

theorem shift_carry (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (b : p.E (r-1) (t-2)) (f : ¬front p r (t-2))
    (u : old p r t) (v : old p r (t-2)) : leaves p r t := by
  right; right
  unfold carry
  rw [Nat.sub_add_cancel (by omega)]
  exact ⟨f,b,v,u⟩

theorem shift_long (hr : 3 ≤ r) (ht : 2*r+4 ≤ t)
    (b : p.E (r-1) (t-1)) (u : p.E r (t-2-r)) (v : ¬p.E r (t-r)) :
    leaves p r t := by
  right; left
  unfold long front fall
  rw [show t-r+1+r-2=t-1 by omega,Nat.add_sub_cancel,show t-r-2=t-2-r by omega]
  exact ⟨b,u,v⟩

#print axioms single
#print axioms before
#print axioms shift_short
#print axioms shift_long
end
end BCert.RiseTransfer
