import FlowCopy

/-!
The full two-step rule can replace the input by a known bit,
take either parent, or take their conjunction. At an interior site
the only forced changes against two agreeing parents are the two
constant cases.
-/
namespace BCert.Second.Trace

variable {p : Field} {i x r t : Nat}

def zeroAt (p : Field) (i x : Nat) := p.E (i-1) (x+i)

def oneAt (p : Field) (i x : Nat) :=
  ¬zeroAt p i x ∧ (p.E i (x-1) ∨ (p.E (i-1) (x+i-1) ∧ p.H i (x-1)))

def joinAt (p : Field) (i x : Nat) :=
  p.E (i-1) (x+i-1) ∨ p.E i (x+i-2) ∨ p.E i (x-1)

def allowAt (p : Field) (i x : Nat) :=
  p.E (i-1) x ∨ p.E i (x-1) ∨ p.E i (x-i) ∨ p.H i (x-1)

theorem rawFlow (l : Laws p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/i)%2=0) (c : ((x+i-2)/i)%2=0) :
    p.E i (x+i) ↔ ¬zeroAt p i x ∧ joinAt p i x ∧ allowAt p i x := by
  have old := l.e (i:=i) (j:=x) (by omega) (by omega)
  have mid := l.e (i:=i) (j:=x+i-1) (by omega) (by omega)
  rw [show x+i-1-1=x+i-2 by omega,show x+i-1-i=x-1 by omega] at mid
  have a : ¬p.E i (x+i-1) ↔ joinAt p i x := by
    rw [mid]
    unfold joinAt
    by_cases u : p.E (i-1) (x+i-1) <;> by_cases v : p.E i (x+i-2) <;>
      simp [u,v,l.ban (by omega : 0<i) c]
  have z : ¬p.E i x ↔ allowAt p i x := by
    rw [old]
    unfold allowAt
    by_cases u : p.E (i-1) x <;> by_cases v : p.E i (x-1) <;>
      by_cases w : p.E i (x-i) <;> simp [u,v,w]
  rw [l.e (by omega) (by omega),a,Nat.add_sub_cancel,z]
  simp [zeroAt,l.ban (by omega : 0<i) b]

theorem dominant {V U W L R A : Prop} (incompat : V → ¬U) :
    ((V ∨ L ∨ W) ∧ (U ∨ W ∨ R ∨ A)) ↔
    (W ∨ (V ∧ A)) ∨ (L ∧ (U ∨ A)) ∨ (V ∧ R) ∨ (L ∧ R) := by
  constructor
  · rintro ⟨v|l|w,u|w|r|a⟩
    all_goals first
      | exact (incompat v u).elim
      | exact .inl (.inl w)
      | exact .inl (.inr ⟨v,a⟩)
      | exact .inr (.inl ⟨l,.inl u⟩)
      | exact .inr (.inl ⟨l,.inr a⟩)
      | exact .inr (.inr (.inl ⟨v,r⟩))
      | exact .inr (.inr (.inr ⟨l,r⟩))
  · rintro ((w|⟨v,a⟩)|⟨l,u|a⟩|⟨v,r⟩|⟨l,r⟩)
    · exact ⟨.inr (.inr w),.inr (.inl w)⟩
    · exact ⟨.inl v,.inr (.inr (.inr a))⟩
    · exact ⟨.inr (.inl l),.inl u⟩
    · exact ⟨.inr (.inl l),.inr (.inr (.inr a))⟩
    · exact ⟨.inl v,.inr (.inr (.inl r))⟩
    · exact ⟨.inr (.inl l),.inr (.inr (.inl r))⟩

theorem fullFlow (l : Laws p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/i)%2=0) (c : ((x+i-2)/i)%2=0) :
    p.E i (x+i) ↔ oneAt p i x ∨ ¬zeroAt p i x ∧
      ((p.E i (x+i-2) ∧ (p.E (i-1) x ∨ p.H i (x-1))) ∨
       (p.E (i-1) (x+i-1) ∧ p.E i (x-i)) ∨ (p.E i (x+i-2) ∧ p.E i (x-i))) := by
  have ex : p.E (i-1) (x+i-1) → ¬p.E (i-1) x := by
    intro h
    have n := ((l.e (by omega) (by omega)).mp h).2.2.1
    rw [show x+i-1-(i-1)=x by omega] at n
    exact n
  rw [rawFlow l hi hx b c]
  unfold joinAt allowAt oneAt
  rw [dominant ex,and_or_left]

theorem limits (l : Laws p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/i)%2=0) (c : ((x+i-2)/i)%2=0) :
    (oneAt p i x → p.E i (x+i)) ∧ (zeroAt p i x → ¬p.E i (x+i)) ∧
    (p.E i (x+i) → ¬p.E i (x+i-2) → ¬p.E i (x-i) → oneAt p i x) ∧
    (¬p.E i (x+i) → p.E i (x+i-2) → p.E i (x-i) → zeroAt p i x) := by
  have rule := fullFlow l hi hx b c
  refine ⟨fun u => rule.mpr (.inl u),fun u v => (rawFlow l hi hx b c |>.mp v).1 u,?_,?_⟩
  · intro g left old
    rcases rule.mp g with u|⟨_,h|h|h⟩
    · exact u
    · exact (left h.1).elim
    · exact (old h.2).elim
    exact (left h.1).elim
  intro g left old
  exact Classical.byContradiction fun no => g (rule.mpr
    (.inr ⟨no,.inr (.inr ⟨left,old⟩)⟩))

#print axioms rawFlow
#print axioms dominant
#print axioms fullFlow
#print axioms limits
end BCert.Second.Trace
