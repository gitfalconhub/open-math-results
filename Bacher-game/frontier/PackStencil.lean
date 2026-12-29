import PackPhases
import SecondStrip

/-! A propositional presentation of the paired recurrences. Each
clause is exposed as a function from the denials of its literals
to False, using the convention of SecondStrip. -/
namespace BCert.Counterflow
open BCert.Row12.SecondStrip (r3 r4 sign)

structure Surface where
  E : Nat → Nat → Nat → Prop
  H : Nat → Nat → Nat → Prop
  D : Nat → Nat → Nat → Prop

def inv (k : Nat) (u v : Prop) : Prop :=
  if k=0 then ¬u → ¬v → False else v → u → False

def oddSet (a t z : Nat) : Bool := ready a t z && a%2==1
def dark (a t z : Nat) : Bool := ready a t z && a%2==0 && z%2==1
def light (a t z : Nat) : Bool := ready a t z && a%2==0 && z%2==0

structure Rules (w : Surface) : Prop where
  main : ∀ a t z k, site a t z = true →
    r4 k (w.E a t z) (w.E (a+1) t z) (w.E a t (z-1))
      (w.H a t (z-1)) (w.E a (t+1) (z+a))
  next : ∀ a t z k, site a t z = true →
    r3 k (w.D a t z) (w.D (a+1) t z) (w.D a t (z-1)) (w.H a t z)
  mixed : ∀ a t z k, (site a t z && day a t==1) = true →
    r4 k (w.H a t z) (w.D (a+1) t z) (w.H (a+1) t z)
      (w.H a t (z-1)) (w.E a t z)
  shut : ∀ a t z, (site a t z && day a t==0) = true → w.H a t z → False
  wash : ∀ a t z, swept a t z = true → w.E a t z → False
  drift : ∀ a t z, running a t z = true → sign (w.D a t z) (z%2==1)
  redE : ∀ a t z, oddSet a t z = true → sign (w.E a t z) (z%2==1)
  redD : ∀ a t z, oddSet a t z = true → sign (w.D a t z) (z%2==1)
  redH : ∀ a t z, oddSet a t z = true → w.H a t z → False
  offE : ∀ a t z, dark a t z = true → w.E a t z → False
  offD : ∀ a t z, dark a t z = true → w.D a t z → False
  offH : ∀ a t z, dark a t z = true → w.H a t z → False
  invE : ∀ a t z k, light a t z = true → inv k (w.E a t z) (w.E a (t+1) (z+a))
  invH : ∀ a t z k, (light a t z && day a t==1) = true → inv k (w.H a t z) (w.E a t z)
  invD : ∀ a t z k, light a t z = true → inv k (w.D a t z) (w.H a t z)

def excerpt (L : Advance.Field) (b i s : Nat) : Surface where
  E a t z := L.E (i-a) (col b i s t z)
  H a t z := L.H (i-a) (col b i s t z)
  D a t z := L.D (i-a) (col b i s t z)

variable {a b i s t z : Nat} {L : Advance.Field}

theorem reverse {u v : Prop} (k : Nat) (h : u ↔ ¬v) : inv k u v := by
  unfold inv
  split
  · exact fun x y => x (h.mpr y)
  exact fun y x => h.mp x y

theorem red (u : Temperature L) (p : Interior b i s) (h : oddSet a t z = true) :
    ((excerpt L b i s).E a t z ↔ (z%2==1)=true) ∧
    ((excerpt L b i s).D a t z ↔ (z%2==1)=true) ∧ ¬(excerpt L b i s).H a t z := by
  simp only [oddSet,Bool.and_eq_true,beq_iff_eq] at h
  have ha := (of_decide_eq_true ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h.1).1).1).1
  have big := p.large
  have ev := p.even
  have sz := p.size
  have reg := phase u p h.1
  rw [Advance.Regular,if_pos (by omega : (i-a)%2=1),parity p] at reg
  simpa only [excerpt,beq_iff_eq] using reg

theorem black (u : Temperature L) (p : Interior b i s) (h : dark a t z = true) :
    ¬(excerpt L b i s).E a t z ∧ ¬(excerpt L b i s).D a t z ∧
    ¬(excerpt L b i s).H a t z := by
  simp only [dark,Bool.and_eq_true,beq_iff_eq] at h
  have ha := (of_decide_eq_true ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h.1.1).1).1).1
  have big := p.large
  have ev := p.even
  have sz := p.size
  exact Advance.evenOff (phase u p h.1.1) (by omega) ((parity p).trans h.2)

theorem white (u : Temperature L) (p : Interior b i s) (h : light a t z = true) :
    let w := excerpt L b i s
    (w.E a t z ↔ ¬w.E a (t+1) (z+a)) ∧
    (w.H a t z ↔ day a t=1 ∧ ¬w.E a t z) ∧ (w.D a t z ↔ ¬w.H a t z) := by
  simp only [light,Bool.and_eq_true,beq_iff_eq] at h
  have loc := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h.1.1).1).1
  obtain ⟨ha,ht,_⟩ := of_decide_eq_true loc
  have big := p.large
  have ev := p.even
  have sz := p.size
  have reg := Advance.evenOn (phase u p h.1.1) (by omega) ((parity p).trans h.2)
  rw [Advance.EvenRule,lag p ha ht,gate p loc] at reg
  exact reg

end BCert.Counterflow
open BCert.Counterflow
#print axioms red
#print axioms black
#print axioms white
