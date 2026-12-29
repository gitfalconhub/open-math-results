import SecondTable

/-! The coordinates describe four narrow bands about qN. The symbols
in the certificate have no assigned values beyond the displayed laws.
No solver verdict is an assumption. -/
namespace BCert.Row12.SecondStrip

structure Board where
  E : Nat → Nat → Nat → Prop
  H : Nat → Nat → Nat → Prop
  D : Nat → Nat → Nat → Prop
  smallE : Nat → Nat → Prop
  smallH : Nat → Nat → Prop

def base (i a : Nat) : Nat := 744 - (744+a)%(2*i)
def tinyE (i a : Nat) : Bool :=
  if i%2=1 then a%2 == 1 else Table.bit (2*i) (2*base i a)
def tinyH (i a : Nat) : Bool :=
  if i%2=1 then false else Table.bit (2*i) (2*base i a+1)

def tiny (i a : Nat) : Bool := decide (1 ≤ i ∧ i ≤ 42 ∧ 2 ≤ a ∧ a ≤ 32)
def diag (a : Nat) : Bool := decide (2 ≤ a ∧ a ≤ 32)
def boundary (a : Nat) : Bool := decide (2 ≤ a ∧ a ≤ 32 ∧ a%4=1)
def area (q a z : Nat) : Bool :=
  decide (1 ≤ q ∧ q ≤ 4 ∧ 2 ≤ a ∧ a ≤ 32 ∧
    1 ≤ z ∧ z ≤ 80 ∧ 40 ≤ q*a+z ∧ (q=1 → 40<a+z))

def lag (w : Board) (q a z : Nat) : Prop :=
  if q=1 then w.smallE (a+z-40) a else w.E (q-1) a (z+a)

/-- Clause representation used by the proof. A positive unit of
a proposition P is written as its double negation. -/
def sign (x : Prop) (b : Bool) := if b then ¬x → False else x → False
def r2 (t : Nat) (o x y : Prop) : Prop :=
  match t with
  | 0 => ¬o → ¬x → ¬y → False
  | 1 => x → o → False
  | _ => y → o → False
def r3 (t : Nat) (o x y z : Prop) : Prop :=
  match t with
  | 0 => ¬o → ¬x → ¬y → ¬z → False
  | 1 => x → o → False
  | 2 => y → o → False
  | _ => z → o → False
def r4 (t : Nat) (o x y z g : Prop) : Prop :=
  match t with
  | 0 => ¬o → ¬x → ¬y → ¬z → ¬g → False
  | 1 => x → o → False
  | 2 => y → o → False
  | 3 => z → o → False
  | _ => g → o → False

theorem signed {x : Prop} {b : Bool} (h : x ↔ b = true) : sign x b := by
  cases b
  · exact fun t => Bool.false_ne_true (h.mp t)
  exact fun t => t (h.mpr rfl)

theorem two {o x y : Prop} (h : o ↔ ¬x ∧ ¬y) (t : Nat) : r2 t o x y := by
  unfold r2
  split
  · exact fun a b c => a (h.mpr ⟨b,c⟩)
  · exact fun a b => (h.mp b).1 a
  exact fun a b => (h.mp b).2 a

theorem three {o x y z : Prop} (h : o ↔ ¬x ∧ ¬y ∧ ¬z) (t : Nat) : r3 t o x y z := by
  unfold r3
  split
  · exact fun a b c d => a (h.mpr ⟨b,c,d⟩)
  · exact fun a b => (h.mp b).1 a
  · exact fun a b => (h.mp b).2.1 a
  exact fun a b => (h.mp b).2.2 a

theorem four {o x y z g : Prop} (h : o ↔ ¬x ∧ ¬y ∧ ¬z ∧ ¬g) (t : Nat) :
    r4 t o x y z g := by
  unfold r4
  split
  · exact fun a b c d e => a (h.mpr ⟨b,c,d,e⟩)
  · exact fun a b => (h.mp b).1 a
  · exact fun a b => (h.mp b).2.1 a
  · exact fun a b => (h.mp b).2.2.1 a
  exact fun a b => (h.mp b).2.2.2 a

def request (z : Nat) := decide (48 ≤ z ∧ z ≤ 58 ∧ z%2=0)

structure Rules (w : Board) : Prop where
  smallE : ∀ i a, tiny i a = true → sign (w.smallE i a) (tinyE i a)
  smallH : ∀ i a, tiny i a = true → sign (w.smallH i a) (tinyH i a)
  corner : ∀ a, diag a = true → sign (w.E 1 a (40-a)) (a%4==1)
  hit : ∀ a, boundary a = true → (¬w.H 1 a (41-a)) → False
  avoid : ∀ a, diag a = true → w.E 1 (a+1) (40-a) → w.E 1 a (40-a) → False
  mix : ∀ a t, diag a = true →
    r3 t (w.H 1 a (40-a)) (w.D 1 (a+1) (40-a))
      (w.H 1 (a+1) (40-a)) (w.E 1 a (40-a))
  pair : ∀ a t, diag a = true →
    r2 t (w.D 1 a (40-a)) (w.D 1 (a+1) (40-a)) (w.H 1 a (40-a))
  main : ∀ q a z t, area q a z = true →
    r4 t (w.E q a z) (w.E q (a+1) z) (w.E q a (z-1))
      (w.H q a (z-1)) (lag w q a z)
  opened : ∀ q a z t, (area q a z && q%2==1) = true →
    r4 t (w.H q a z) (w.D q (a+1) z) (w.H q (a+1) z)
      (w.H q a (z-1)) (w.E q a z)
  closed : ∀ q a z, (area q a z && q%2==0) = true → w.H q a z → False
  triangle : ∀ a z t, area 1 a z = true →
    r4 t (w.D 1 a z) (w.D 1 (a+1) z) (w.D 1 a (z-1))
      (w.H 1 a z) (w.smallH (a+z-40) a)
  remote : ∀ a z t, area 3 a z = true →
    r3 t (w.D 3 a z) (w.D 3 (a+1) z) (w.D 3 a (z-1)) (w.H 3 a z)

def Demand (w : Board) : Prop :=
  ∀ z, request z = true → sign (w.E 4 2 z) (z%4==0)

#print axioms signed
#print axioms four

end BCert.Row12.SecondStrip
