
/-!
A finite obstruction for the first even observation in an aligned
left-hand row. Only the local logical implications below are assumed.

The intended game interpretation uses N = 2(k+1). Index (a,z) denotes
row N-a and column N+z-4, or 2*N+z-4 for the closed observation T.
The corner at (2,2) is the equal-heaps site. The triangular crossed
inputs (v = z-4) are specified on a small list of sites. See the note
for the separate arithmetic and game interpretation.
-/

namespace BCert.Row12.LeftCertificate

structure Field where
  E : Nat → Nat → Prop
  H : Nat → Nat → Prop
  D : Nat → Nat → Prop
  T : Nat → Nat → Prop

/-- Sites using the ordinary triangular updates. Excludes the diagonal. -/
def triangle (a z : Nat) : Bool :=
  match a with
  | 13 => 12 ≤ z && z ≤ 14
  | 12 => 8 ≤ z && z ≤ 14
  | 11 => 7 ≤ z && z ≤ 14
  | 10 => 8 ≤ z && z ≤ 15
  | 9 => 7 ≤ z && z ≤ 16
  | 8 => 7 ≤ z && z ≤ 16
  | 7 => 7 ≤ z && z ≤ 15
  | 6 => 6 ≤ z && z ≤ 14
  | 5 => 2 ≤ z && z ≤ 13
  | 4 => 1 ≤ z && z ≤ 11
  | 3 => 2 ≤ z && z ≤ 11
  | 2 => 3 ≤ z && z ≤ 10
  | _ => false

/-- Sites in the closed quotient. -/
def closed (a z : Nat) : Bool :=
  match a with
  | 9 => z == 4
  | 8 => 3 ≤ z && z ≤ 8
  | 7 | 6 | 4 => 2 ≤ z && z ≤ 8
  | 5 | 3 => 3 ≤ z && z ≤ 8
  | 2 => 4 ≤ z && z ≤ 8
  | _ => false

def special (a z : Nat) : Bool :=
  (a == 10 && z == 14) || (a == 8 && z == 8) ||
  (a == 4 && (z == 2 || z == 10))

/-- Crossed E one. -/
def lag (a z : Nat) : Bool :=
  (a % 2 == 1 && z % 2 == 0) || special a z

/-- Crossed H one. -/
def cross (a z : Nat) : Bool :=
  a % 2 == 0 && z % 2 == 0 && !(special a z)

structure Laws (p : Field) : Prop where
  cornerNorth : p.H 3 1 → ¬p.D 4 1
  cornerE : ¬p.E 2 2
  cornerH : ¬p.D 3 2 → ¬p.H 3 2 → p.H 2 2
  ordinary : ∀ a z, triangle a z = true →
    (if lag a z then ¬p.E a z else
      (p.E a z ↔ ¬p.E (a+1) z ∧ ¬p.E a (z-1) ∧ ¬p.H a (z-1)))
  mixed : ∀ a z, triangle a z = true →
    (p.H a z ↔ ¬p.D (a+1) z ∧ ¬p.H (a+1) z ∧ ¬p.H a (z-1) ∧ ¬p.E a z)
  diagonal : ∀ a z, triangle a z = true →
    (if cross a z then ¬p.D a z else
      (p.D a z ↔ ¬p.D (a+1) z ∧ ¬p.D a (z-1) ∧ ¬p.H a z))
  observation : ∀ a z, closed a z = true →
    (p.T a z ↔ ¬p.T (a+1) z ∧ ¬p.T a (z-1) ∧ ¬p.E a (z+a))


/- The following certificate uses direct propositional deductions. -/
private structure Blocked (p : Field) : Prop extends Laws p where
  left : p.T 2 4
  gap : ¬p.T 2 6
  right : p.T 2 8

variable {p : Field}

private theorem E13_12 (w : Blocked p) : ¬p.E 13 12 :=
  w.ordinary 13 12 rfl
private theorem E13_14 (w : Blocked p) : ¬p.E 13 14 :=
  w.ordinary 13 14 rfl
private theorem D12_8 (w : Blocked p) : ¬p.D 12 8 :=
  w.diagonal 12 8 rfl
private theorem E12_9 (w : Blocked p) : p.E 12 9 ↔ ¬p.E 13 9 ∧ ¬p.E 12 8 ∧ ¬p.H 12 8 :=
  w.ordinary 12 9 rfl
private theorem D12_10 (w : Blocked p) : ¬p.D 12 10 :=
  w.diagonal 12 10 rfl
private theorem E12_11 (w : Blocked p) : p.E 12 11 ↔ ¬p.E 13 11 ∧ ¬p.E 12 10 ∧ ¬p.H 12 10 :=
  w.ordinary 12 11 rfl
private theorem H12_11 (w : Blocked p) : p.H 12 11 ↔ ¬p.D 13 11 ∧ ¬p.H 13 11 ∧ ¬p.H 12 10 ∧ ¬p.E 12 11 :=
  w.mixed 12 11 rfl
private theorem E12_12 (w : Blocked p) : p.E 12 12 ↔ ¬p.E 13 12 ∧ ¬p.E 12 11 ∧ ¬p.H 12 11 :=
  w.ordinary 12 12 rfl
private theorem H12_12 (w : Blocked p) : p.H 12 12 ↔ ¬p.D 13 12 ∧ ¬p.H 13 12 ∧ ¬p.H 12 11 ∧ ¬p.E 12 12 :=
  w.mixed 12 12 rfl
private theorem D12_12 (w : Blocked p) : ¬p.D 12 12 :=
  w.diagonal 12 12 rfl
private theorem E12_13 (w : Blocked p) : p.E 12 13 ↔ ¬p.E 13 13 ∧ ¬p.E 12 12 ∧ ¬p.H 12 12 :=
  w.ordinary 12 13 rfl
private theorem E12_14 (w : Blocked p) : p.E 12 14 ↔ ¬p.E 13 14 ∧ ¬p.E 12 13 ∧ ¬p.H 12 13 :=
  w.ordinary 12 14 rfl
private theorem H12_14 (w : Blocked p) : p.H 12 14 ↔ ¬p.D 13 14 ∧ ¬p.H 13 14 ∧ ¬p.H 12 13 ∧ ¬p.E 12 14 :=
  w.mixed 12 14 rfl
private theorem D12_14 (w : Blocked p) : ¬p.D 12 14 :=
  w.diagonal 12 14 rfl
private theorem D11_7 (w : Blocked p) : p.D 11 7 ↔ ¬p.D 12 7 ∧ ¬p.D 11 6 ∧ ¬p.H 11 7 :=
  w.diagonal 11 7 rfl
private theorem E11_8 (w : Blocked p) : ¬p.E 11 8 :=
  w.ordinary 11 8 rfl
private theorem H11_8 (w : Blocked p) : p.H 11 8 ↔ ¬p.D 12 8 ∧ ¬p.H 12 8 ∧ ¬p.H 11 7 ∧ ¬p.E 11 8 :=
  w.mixed 11 8 rfl
private theorem D11_8 (w : Blocked p) : p.D 11 8 ↔ ¬p.D 12 8 ∧ ¬p.D 11 7 ∧ ¬p.H 11 8 :=
  w.diagonal 11 8 rfl
private theorem E11_9 (w : Blocked p) : p.E 11 9 ↔ ¬p.E 12 9 ∧ ¬p.E 11 8 ∧ ¬p.H 11 8 :=
  w.ordinary 11 9 rfl
private theorem H11_9 (w : Blocked p) : p.H 11 9 ↔ ¬p.D 12 9 ∧ ¬p.H 12 9 ∧ ¬p.H 11 8 ∧ ¬p.E 11 9 :=
  w.mixed 11 9 rfl
private theorem D11_9 (w : Blocked p) : p.D 11 9 ↔ ¬p.D 12 9 ∧ ¬p.D 11 8 ∧ ¬p.H 11 9 :=
  w.diagonal 11 9 rfl
private theorem E11_10 (w : Blocked p) : ¬p.E 11 10 :=
  w.ordinary 11 10 rfl
private theorem H11_10 (w : Blocked p) : p.H 11 10 ↔ ¬p.D 12 10 ∧ ¬p.H 12 10 ∧ ¬p.H 11 9 ∧ ¬p.E 11 10 :=
  w.mixed 11 10 rfl
private theorem D11_10 (w : Blocked p) : p.D 11 10 ↔ ¬p.D 12 10 ∧ ¬p.D 11 9 ∧ ¬p.H 11 10 :=
  w.diagonal 11 10 rfl
private theorem E11_11 (w : Blocked p) : p.E 11 11 ↔ ¬p.E 12 11 ∧ ¬p.E 11 10 ∧ ¬p.H 11 10 :=
  w.ordinary 11 11 rfl
private theorem H11_11 (w : Blocked p) : p.H 11 11 ↔ ¬p.D 12 11 ∧ ¬p.H 12 11 ∧ ¬p.H 11 10 ∧ ¬p.E 11 11 :=
  w.mixed 11 11 rfl
private theorem E11_12 (w : Blocked p) : ¬p.E 11 12 :=
  w.ordinary 11 12 rfl
private theorem H11_12 (w : Blocked p) : p.H 11 12 ↔ ¬p.D 12 12 ∧ ¬p.H 12 12 ∧ ¬p.H 11 11 ∧ ¬p.E 11 12 :=
  w.mixed 11 12 rfl
private theorem H11_13 (w : Blocked p) : p.H 11 13 ↔ ¬p.D 12 13 ∧ ¬p.H 12 13 ∧ ¬p.H 11 12 ∧ ¬p.E 11 13 :=
  w.mixed 11 13 rfl
private theorem E11_14 (w : Blocked p) : ¬p.E 11 14 :=
  w.ordinary 11 14 rfl
private theorem H11_14 (w : Blocked p) : p.H 11 14 ↔ ¬p.D 12 14 ∧ ¬p.H 12 14 ∧ ¬p.H 11 13 ∧ ¬p.E 11 14 :=
  w.mixed 11 14 rfl
private theorem D11_14 (w : Blocked p) : p.D 11 14 ↔ ¬p.D 12 14 ∧ ¬p.D 11 13 ∧ ¬p.H 11 14 :=
  w.diagonal 11 14 rfl
private theorem H10_8 (w : Blocked p) : p.H 10 8 ↔ ¬p.D 11 8 ∧ ¬p.H 11 8 ∧ ¬p.H 10 7 ∧ ¬p.E 10 8 :=
  w.mixed 10 8 rfl
private theorem D10_8 (w : Blocked p) : ¬p.D 10 8 :=
  w.diagonal 10 8 rfl
private theorem E10_9 (w : Blocked p) : p.E 10 9 ↔ ¬p.E 11 9 ∧ ¬p.E 10 8 ∧ ¬p.H 10 8 :=
  w.ordinary 10 9 rfl
private theorem H10_9 (w : Blocked p) : p.H 10 9 ↔ ¬p.D 11 9 ∧ ¬p.H 11 9 ∧ ¬p.H 10 8 ∧ ¬p.E 10 9 :=
  w.mixed 10 9 rfl
private theorem D10_9 (w : Blocked p) : p.D 10 9 ↔ ¬p.D 11 9 ∧ ¬p.D 10 8 ∧ ¬p.H 10 9 :=
  w.diagonal 10 9 rfl
private theorem E10_10 (w : Blocked p) : p.E 10 10 ↔ ¬p.E 11 10 ∧ ¬p.E 10 9 ∧ ¬p.H 10 9 :=
  w.ordinary 10 10 rfl
private theorem H10_10 (w : Blocked p) : p.H 10 10 ↔ ¬p.D 11 10 ∧ ¬p.H 11 10 ∧ ¬p.H 10 9 ∧ ¬p.E 10 10 :=
  w.mixed 10 10 rfl
private theorem D10_10 (w : Blocked p) : ¬p.D 10 10 :=
  w.diagonal 10 10 rfl
private theorem E10_11 (w : Blocked p) : p.E 10 11 ↔ ¬p.E 11 11 ∧ ¬p.E 10 10 ∧ ¬p.H 10 10 :=
  w.ordinary 10 11 rfl
private theorem H10_11 (w : Blocked p) : p.H 10 11 ↔ ¬p.D 11 11 ∧ ¬p.H 11 11 ∧ ¬p.H 10 10 ∧ ¬p.E 10 11 :=
  w.mixed 10 11 rfl
private theorem D10_11 (w : Blocked p) : p.D 10 11 ↔ ¬p.D 11 11 ∧ ¬p.D 10 10 ∧ ¬p.H 10 11 :=
  w.diagonal 10 11 rfl
private theorem E10_12 (w : Blocked p) : p.E 10 12 ↔ ¬p.E 11 12 ∧ ¬p.E 10 11 ∧ ¬p.H 10 11 :=
  w.ordinary 10 12 rfl
private theorem H10_12 (w : Blocked p) : p.H 10 12 ↔ ¬p.D 11 12 ∧ ¬p.H 11 12 ∧ ¬p.H 10 11 ∧ ¬p.E 10 12 :=
  w.mixed 10 12 rfl
private theorem D10_12 (w : Blocked p) : ¬p.D 10 12 :=
  w.diagonal 10 12 rfl
private theorem E10_13 (w : Blocked p) : p.E 10 13 ↔ ¬p.E 11 13 ∧ ¬p.E 10 12 ∧ ¬p.H 10 12 :=
  w.ordinary 10 13 rfl
private theorem H10_13 (w : Blocked p) : p.H 10 13 ↔ ¬p.D 11 13 ∧ ¬p.H 11 13 ∧ ¬p.H 10 12 ∧ ¬p.E 10 13 :=
  w.mixed 10 13 rfl
private theorem D10_13 (w : Blocked p) : p.D 10 13 ↔ ¬p.D 11 13 ∧ ¬p.D 10 12 ∧ ¬p.H 10 13 :=
  w.diagonal 10 13 rfl
private theorem H10_14 (w : Blocked p) : p.H 10 14 ↔ ¬p.D 11 14 ∧ ¬p.H 11 14 ∧ ¬p.H 10 13 ∧ ¬p.E 10 14 :=
  w.mixed 10 14 rfl
private theorem D10_14 (w : Blocked p) : p.D 10 14 ↔ ¬p.D 11 14 ∧ ¬p.D 10 13 ∧ ¬p.H 10 14 :=
  w.diagonal 10 14 rfl
private theorem D10_15 (w : Blocked p) : p.D 10 15 ↔ ¬p.D 11 15 ∧ ¬p.D 10 14 ∧ ¬p.H 10 15 :=
  w.diagonal 10 15 rfl
private theorem D9_7 (w : Blocked p) : p.D 9 7 ↔ ¬p.D 10 7 ∧ ¬p.D 9 6 ∧ ¬p.H 9 7 :=
  w.diagonal 9 7 rfl
private theorem E9_8 (w : Blocked p) : ¬p.E 9 8 :=
  w.ordinary 9 8 rfl
private theorem H9_8 (w : Blocked p) : p.H 9 8 ↔ ¬p.D 10 8 ∧ ¬p.H 10 8 ∧ ¬p.H 9 7 ∧ ¬p.E 9 8 :=
  w.mixed 9 8 rfl
private theorem D9_8 (w : Blocked p) : p.D 9 8 ↔ ¬p.D 10 8 ∧ ¬p.D 9 7 ∧ ¬p.H 9 8 :=
  w.diagonal 9 8 rfl
private theorem E9_9 (w : Blocked p) : p.E 9 9 ↔ ¬p.E 10 9 ∧ ¬p.E 9 8 ∧ ¬p.H 9 8 :=
  w.ordinary 9 9 rfl
private theorem H9_9 (w : Blocked p) : p.H 9 9 ↔ ¬p.D 10 9 ∧ ¬p.H 10 9 ∧ ¬p.H 9 8 ∧ ¬p.E 9 9 :=
  w.mixed 9 9 rfl
private theorem D9_9 (w : Blocked p) : p.D 9 9 ↔ ¬p.D 10 9 ∧ ¬p.D 9 8 ∧ ¬p.H 9 9 :=
  w.diagonal 9 9 rfl
private theorem E9_10 (w : Blocked p) : ¬p.E 9 10 :=
  w.ordinary 9 10 rfl
private theorem H9_10 (w : Blocked p) : p.H 9 10 ↔ ¬p.D 10 10 ∧ ¬p.H 10 10 ∧ ¬p.H 9 9 ∧ ¬p.E 9 10 :=
  w.mixed 9 10 rfl
private theorem D9_10 (w : Blocked p) : p.D 9 10 ↔ ¬p.D 10 10 ∧ ¬p.D 9 9 ∧ ¬p.H 9 10 :=
  w.diagonal 9 10 rfl
private theorem E9_11 (w : Blocked p) : p.E 9 11 ↔ ¬p.E 10 11 ∧ ¬p.E 9 10 ∧ ¬p.H 9 10 :=
  w.ordinary 9 11 rfl
private theorem H9_11 (w : Blocked p) : p.H 9 11 ↔ ¬p.D 10 11 ∧ ¬p.H 10 11 ∧ ¬p.H 9 10 ∧ ¬p.E 9 11 :=
  w.mixed 9 11 rfl
private theorem D9_11 (w : Blocked p) : p.D 9 11 ↔ ¬p.D 10 11 ∧ ¬p.D 9 10 ∧ ¬p.H 9 11 :=
  w.diagonal 9 11 rfl
private theorem E9_12 (w : Blocked p) : ¬p.E 9 12 :=
  w.ordinary 9 12 rfl
private theorem H9_12 (w : Blocked p) : p.H 9 12 ↔ ¬p.D 10 12 ∧ ¬p.H 10 12 ∧ ¬p.H 9 11 ∧ ¬p.E 9 12 :=
  w.mixed 9 12 rfl
private theorem D9_12 (w : Blocked p) : p.D 9 12 ↔ ¬p.D 10 12 ∧ ¬p.D 9 11 ∧ ¬p.H 9 12 :=
  w.diagonal 9 12 rfl
private theorem E9_13 (w : Blocked p) : p.E 9 13 ↔ ¬p.E 10 13 ∧ ¬p.E 9 12 ∧ ¬p.H 9 12 :=
  w.ordinary 9 13 rfl
private theorem H9_13 (w : Blocked p) : p.H 9 13 ↔ ¬p.D 10 13 ∧ ¬p.H 10 13 ∧ ¬p.H 9 12 ∧ ¬p.E 9 13 :=
  w.mixed 9 13 rfl
private theorem D9_13 (w : Blocked p) : p.D 9 13 ↔ ¬p.D 10 13 ∧ ¬p.D 9 12 ∧ ¬p.H 9 13 :=
  w.diagonal 9 13 rfl
private theorem E9_14 (w : Blocked p) : ¬p.E 9 14 :=
  w.ordinary 9 14 rfl
private theorem D9_14 (w : Blocked p) : p.D 9 14 ↔ ¬p.D 10 14 ∧ ¬p.D 9 13 ∧ ¬p.H 9 14 :=
  w.diagonal 9 14 rfl
private theorem D9_15 (w : Blocked p) : p.D 9 15 ↔ ¬p.D 10 15 ∧ ¬p.D 9 14 ∧ ¬p.H 9 15 :=
  w.diagonal 9 15 rfl
private theorem E9_16 (w : Blocked p) : ¬p.E 9 16 :=
  w.ordinary 9 16 rfl
private theorem H8_7 (w : Blocked p) : p.H 8 7 ↔ ¬p.D 9 7 ∧ ¬p.H 9 7 ∧ ¬p.H 8 6 ∧ ¬p.E 8 7 :=
  w.mixed 8 7 rfl
private theorem E8_8 (w : Blocked p) : ¬p.E 8 8 :=
  w.ordinary 8 8 rfl
private theorem H8_8 (w : Blocked p) : p.H 8 8 ↔ ¬p.D 9 8 ∧ ¬p.H 9 8 ∧ ¬p.H 8 7 ∧ ¬p.E 8 8 :=
  w.mixed 8 8 rfl
private theorem D8_8 (w : Blocked p) : p.D 8 8 ↔ ¬p.D 9 8 ∧ ¬p.D 8 7 ∧ ¬p.H 8 8 :=
  w.diagonal 8 8 rfl
private theorem E8_9 (w : Blocked p) : p.E 8 9 ↔ ¬p.E 9 9 ∧ ¬p.E 8 8 ∧ ¬p.H 8 8 :=
  w.ordinary 8 9 rfl
private theorem H8_9 (w : Blocked p) : p.H 8 9 ↔ ¬p.D 9 9 ∧ ¬p.H 9 9 ∧ ¬p.H 8 8 ∧ ¬p.E 8 9 :=
  w.mixed 8 9 rfl
private theorem E8_10 (w : Blocked p) : p.E 8 10 ↔ ¬p.E 9 10 ∧ ¬p.E 8 9 ∧ ¬p.H 8 9 :=
  w.ordinary 8 10 rfl
private theorem H8_10 (w : Blocked p) : p.H 8 10 ↔ ¬p.D 9 10 ∧ ¬p.H 9 10 ∧ ¬p.H 8 9 ∧ ¬p.E 8 10 :=
  w.mixed 8 10 rfl
private theorem D8_10 (w : Blocked p) : ¬p.D 8 10 :=
  w.diagonal 8 10 rfl
private theorem E8_11 (w : Blocked p) : p.E 8 11 ↔ ¬p.E 9 11 ∧ ¬p.E 8 10 ∧ ¬p.H 8 10 :=
  w.ordinary 8 11 rfl
private theorem H8_11 (w : Blocked p) : p.H 8 11 ↔ ¬p.D 9 11 ∧ ¬p.H 9 11 ∧ ¬p.H 8 10 ∧ ¬p.E 8 11 :=
  w.mixed 8 11 rfl
private theorem D8_11 (w : Blocked p) : p.D 8 11 ↔ ¬p.D 9 11 ∧ ¬p.D 8 10 ∧ ¬p.H 8 11 :=
  w.diagonal 8 11 rfl
private theorem E8_12 (w : Blocked p) : p.E 8 12 ↔ ¬p.E 9 12 ∧ ¬p.E 8 11 ∧ ¬p.H 8 11 :=
  w.ordinary 8 12 rfl
private theorem H8_12 (w : Blocked p) : p.H 8 12 ↔ ¬p.D 9 12 ∧ ¬p.H 9 12 ∧ ¬p.H 8 11 ∧ ¬p.E 8 12 :=
  w.mixed 8 12 rfl
private theorem D8_12 (w : Blocked p) : ¬p.D 8 12 :=
  w.diagonal 8 12 rfl
private theorem E8_13 (w : Blocked p) : p.E 8 13 ↔ ¬p.E 9 13 ∧ ¬p.E 8 12 ∧ ¬p.H 8 12 :=
  w.ordinary 8 13 rfl
private theorem H8_13 (w : Blocked p) : p.H 8 13 ↔ ¬p.D 9 13 ∧ ¬p.H 9 13 ∧ ¬p.H 8 12 ∧ ¬p.E 8 13 :=
  w.mixed 8 13 rfl
private theorem D8_13 (w : Blocked p) : p.D 8 13 ↔ ¬p.D 9 13 ∧ ¬p.D 8 12 ∧ ¬p.H 8 13 :=
  w.diagonal 8 13 rfl
private theorem E8_14 (w : Blocked p) : p.E 8 14 ↔ ¬p.E 9 14 ∧ ¬p.E 8 13 ∧ ¬p.H 8 13 :=
  w.ordinary 8 14 rfl
private theorem H8_14 (w : Blocked p) : p.H 8 14 ↔ ¬p.D 9 14 ∧ ¬p.H 9 14 ∧ ¬p.H 8 13 ∧ ¬p.E 8 14 :=
  w.mixed 8 14 rfl
private theorem D8_14 (w : Blocked p) : ¬p.D 8 14 :=
  w.diagonal 8 14 rfl
private theorem E8_15 (w : Blocked p) : p.E 8 15 ↔ ¬p.E 9 15 ∧ ¬p.E 8 14 ∧ ¬p.H 8 14 :=
  w.ordinary 8 15 rfl
private theorem H8_15 (w : Blocked p) : p.H 8 15 ↔ ¬p.D 9 15 ∧ ¬p.H 9 15 ∧ ¬p.H 8 14 ∧ ¬p.E 8 15 :=
  w.mixed 8 15 rfl
private theorem E8_16 (w : Blocked p) : p.E 8 16 ↔ ¬p.E 9 16 ∧ ¬p.E 8 15 ∧ ¬p.H 8 15 :=
  w.ordinary 8 16 rfl
private theorem D7_7 (w : Blocked p) : p.D 7 7 ↔ ¬p.D 8 7 ∧ ¬p.D 7 6 ∧ ¬p.H 7 7 :=
  w.diagonal 7 7 rfl
private theorem E7_8 (w : Blocked p) : ¬p.E 7 8 :=
  w.ordinary 7 8 rfl
private theorem H7_8 (w : Blocked p) : p.H 7 8 ↔ ¬p.D 8 8 ∧ ¬p.H 8 8 ∧ ¬p.H 7 7 ∧ ¬p.E 7 8 :=
  w.mixed 7 8 rfl
private theorem E7_9 (w : Blocked p) : p.E 7 9 ↔ ¬p.E 8 9 ∧ ¬p.E 7 8 ∧ ¬p.H 7 8 :=
  w.ordinary 7 9 rfl
private theorem H7_9 (w : Blocked p) : p.H 7 9 ↔ ¬p.D 8 9 ∧ ¬p.H 8 9 ∧ ¬p.H 7 8 ∧ ¬p.E 7 9 :=
  w.mixed 7 9 rfl
private theorem D7_9 (w : Blocked p) : p.D 7 9 ↔ ¬p.D 8 9 ∧ ¬p.D 7 8 ∧ ¬p.H 7 9 :=
  w.diagonal 7 9 rfl
private theorem E7_10 (w : Blocked p) : ¬p.E 7 10 :=
  w.ordinary 7 10 rfl
private theorem H7_10 (w : Blocked p) : p.H 7 10 ↔ ¬p.D 8 10 ∧ ¬p.H 8 10 ∧ ¬p.H 7 9 ∧ ¬p.E 7 10 :=
  w.mixed 7 10 rfl
private theorem D7_10 (w : Blocked p) : p.D 7 10 ↔ ¬p.D 8 10 ∧ ¬p.D 7 9 ∧ ¬p.H 7 10 :=
  w.diagonal 7 10 rfl
private theorem E7_11 (w : Blocked p) : p.E 7 11 ↔ ¬p.E 8 11 ∧ ¬p.E 7 10 ∧ ¬p.H 7 10 :=
  w.ordinary 7 11 rfl
private theorem H7_11 (w : Blocked p) : p.H 7 11 ↔ ¬p.D 8 11 ∧ ¬p.H 8 11 ∧ ¬p.H 7 10 ∧ ¬p.E 7 11 :=
  w.mixed 7 11 rfl
private theorem D7_11 (w : Blocked p) : p.D 7 11 ↔ ¬p.D 8 11 ∧ ¬p.D 7 10 ∧ ¬p.H 7 11 :=
  w.diagonal 7 11 rfl
private theorem E7_12 (w : Blocked p) : ¬p.E 7 12 :=
  w.ordinary 7 12 rfl
private theorem H7_12 (w : Blocked p) : p.H 7 12 ↔ ¬p.D 8 12 ∧ ¬p.H 8 12 ∧ ¬p.H 7 11 ∧ ¬p.E 7 12 :=
  w.mixed 7 12 rfl
private theorem D7_12 (w : Blocked p) : p.D 7 12 ↔ ¬p.D 8 12 ∧ ¬p.D 7 11 ∧ ¬p.H 7 12 :=
  w.diagonal 7 12 rfl
private theorem E7_13 (w : Blocked p) : p.E 7 13 ↔ ¬p.E 8 13 ∧ ¬p.E 7 12 ∧ ¬p.H 7 12 :=
  w.ordinary 7 13 rfl
private theorem H7_13 (w : Blocked p) : p.H 7 13 ↔ ¬p.D 8 13 ∧ ¬p.H 8 13 ∧ ¬p.H 7 12 ∧ ¬p.E 7 13 :=
  w.mixed 7 13 rfl
private theorem D7_13 (w : Blocked p) : p.D 7 13 ↔ ¬p.D 8 13 ∧ ¬p.D 7 12 ∧ ¬p.H 7 13 :=
  w.diagonal 7 13 rfl
private theorem E7_14 (w : Blocked p) : ¬p.E 7 14 :=
  w.ordinary 7 14 rfl
private theorem H7_14 (w : Blocked p) : p.H 7 14 ↔ ¬p.D 8 14 ∧ ¬p.H 8 14 ∧ ¬p.H 7 13 ∧ ¬p.E 7 14 :=
  w.mixed 7 14 rfl
private theorem E7_15 (w : Blocked p) : p.E 7 15 ↔ ¬p.E 8 15 ∧ ¬p.E 7 14 ∧ ¬p.H 7 14 :=
  w.ordinary 7 15 rfl
private theorem D6_6 (w : Blocked p) : ¬p.D 6 6 :=
  w.diagonal 6 6 rfl
private theorem E6_7 (w : Blocked p) : p.E 6 7 ↔ ¬p.E 7 7 ∧ ¬p.E 6 6 ∧ ¬p.H 6 6 :=
  w.ordinary 6 7 rfl
private theorem H6_7 (w : Blocked p) : p.H 6 7 ↔ ¬p.D 7 7 ∧ ¬p.H 7 7 ∧ ¬p.H 6 6 ∧ ¬p.E 6 7 :=
  w.mixed 6 7 rfl
private theorem D6_7 (w : Blocked p) : p.D 6 7 ↔ ¬p.D 7 7 ∧ ¬p.D 6 6 ∧ ¬p.H 6 7 :=
  w.diagonal 6 7 rfl
private theorem E6_8 (w : Blocked p) : p.E 6 8 ↔ ¬p.E 7 8 ∧ ¬p.E 6 7 ∧ ¬p.H 6 7 :=
  w.ordinary 6 8 rfl
private theorem H6_8 (w : Blocked p) : p.H 6 8 ↔ ¬p.D 7 8 ∧ ¬p.H 7 8 ∧ ¬p.H 6 7 ∧ ¬p.E 6 8 :=
  w.mixed 6 8 rfl
private theorem D6_8 (w : Blocked p) : ¬p.D 6 8 :=
  w.diagonal 6 8 rfl
private theorem E6_9 (w : Blocked p) : p.E 6 9 ↔ ¬p.E 7 9 ∧ ¬p.E 6 8 ∧ ¬p.H 6 8 :=
  w.ordinary 6 9 rfl
private theorem H6_9 (w : Blocked p) : p.H 6 9 ↔ ¬p.D 7 9 ∧ ¬p.H 7 9 ∧ ¬p.H 6 8 ∧ ¬p.E 6 9 :=
  w.mixed 6 9 rfl
private theorem D6_9 (w : Blocked p) : p.D 6 9 ↔ ¬p.D 7 9 ∧ ¬p.D 6 8 ∧ ¬p.H 6 9 :=
  w.diagonal 6 9 rfl
private theorem E6_10 (w : Blocked p) : p.E 6 10 ↔ ¬p.E 7 10 ∧ ¬p.E 6 9 ∧ ¬p.H 6 9 :=
  w.ordinary 6 10 rfl
private theorem H6_10 (w : Blocked p) : p.H 6 10 ↔ ¬p.D 7 10 ∧ ¬p.H 7 10 ∧ ¬p.H 6 9 ∧ ¬p.E 6 10 :=
  w.mixed 6 10 rfl
private theorem D6_10 (w : Blocked p) : ¬p.D 6 10 :=
  w.diagonal 6 10 rfl
private theorem E6_11 (w : Blocked p) : p.E 6 11 ↔ ¬p.E 7 11 ∧ ¬p.E 6 10 ∧ ¬p.H 6 10 :=
  w.ordinary 6 11 rfl
private theorem H6_11 (w : Blocked p) : p.H 6 11 ↔ ¬p.D 7 11 ∧ ¬p.H 7 11 ∧ ¬p.H 6 10 ∧ ¬p.E 6 11 :=
  w.mixed 6 11 rfl
private theorem E6_12 (w : Blocked p) : p.E 6 12 ↔ ¬p.E 7 12 ∧ ¬p.E 6 11 ∧ ¬p.H 6 11 :=
  w.ordinary 6 12 rfl
private theorem H6_12 (w : Blocked p) : p.H 6 12 ↔ ¬p.D 7 12 ∧ ¬p.H 7 12 ∧ ¬p.H 6 11 ∧ ¬p.E 6 12 :=
  w.mixed 6 12 rfl
private theorem D6_12 (w : Blocked p) : ¬p.D 6 12 :=
  w.diagonal 6 12 rfl
private theorem E6_13 (w : Blocked p) : p.E 6 13 ↔ ¬p.E 7 13 ∧ ¬p.E 6 12 ∧ ¬p.H 6 12 :=
  w.ordinary 6 13 rfl
private theorem H6_13 (w : Blocked p) : p.H 6 13 ↔ ¬p.D 7 13 ∧ ¬p.H 7 13 ∧ ¬p.H 6 12 ∧ ¬p.E 6 13 :=
  w.mixed 6 13 rfl
private theorem E6_14 (w : Blocked p) : p.E 6 14 ↔ ¬p.E 7 14 ∧ ¬p.E 6 13 ∧ ¬p.H 6 13 :=
  w.ordinary 6 14 rfl
private theorem D5_3 (w : Blocked p) : p.D 5 3 ↔ ¬p.D 6 3 ∧ ¬p.D 5 2 ∧ ¬p.H 5 3 :=
  w.diagonal 5 3 rfl
private theorem E5_4 (w : Blocked p) : ¬p.E 5 4 :=
  w.ordinary 5 4 rfl
private theorem D5_5 (w : Blocked p) : p.D 5 5 ↔ ¬p.D 6 5 ∧ ¬p.D 5 4 ∧ ¬p.H 5 5 :=
  w.diagonal 5 5 rfl
private theorem E5_6 (w : Blocked p) : ¬p.E 5 6 :=
  w.ordinary 5 6 rfl
private theorem H5_6 (w : Blocked p) : p.H 5 6 ↔ ¬p.D 6 6 ∧ ¬p.H 6 6 ∧ ¬p.H 5 5 ∧ ¬p.E 5 6 :=
  w.mixed 5 6 rfl
private theorem D5_6 (w : Blocked p) : p.D 5 6 ↔ ¬p.D 6 6 ∧ ¬p.D 5 5 ∧ ¬p.H 5 6 :=
  w.diagonal 5 6 rfl
private theorem E5_7 (w : Blocked p) : p.E 5 7 ↔ ¬p.E 6 7 ∧ ¬p.E 5 6 ∧ ¬p.H 5 6 :=
  w.ordinary 5 7 rfl
private theorem H5_7 (w : Blocked p) : p.H 5 7 ↔ ¬p.D 6 7 ∧ ¬p.H 6 7 ∧ ¬p.H 5 6 ∧ ¬p.E 5 7 :=
  w.mixed 5 7 rfl
private theorem D5_7 (w : Blocked p) : p.D 5 7 ↔ ¬p.D 6 7 ∧ ¬p.D 5 6 ∧ ¬p.H 5 7 :=
  w.diagonal 5 7 rfl
private theorem E5_8 (w : Blocked p) : ¬p.E 5 8 :=
  w.ordinary 5 8 rfl
private theorem H5_8 (w : Blocked p) : p.H 5 8 ↔ ¬p.D 6 8 ∧ ¬p.H 6 8 ∧ ¬p.H 5 7 ∧ ¬p.E 5 8 :=
  w.mixed 5 8 rfl
private theorem E5_9 (w : Blocked p) : p.E 5 9 ↔ ¬p.E 6 9 ∧ ¬p.E 5 8 ∧ ¬p.H 5 8 :=
  w.ordinary 5 9 rfl
private theorem H5_9 (w : Blocked p) : p.H 5 9 ↔ ¬p.D 6 9 ∧ ¬p.H 6 9 ∧ ¬p.H 5 8 ∧ ¬p.E 5 9 :=
  w.mixed 5 9 rfl
private theorem E5_10 (w : Blocked p) : ¬p.E 5 10 :=
  w.ordinary 5 10 rfl
private theorem H5_10 (w : Blocked p) : p.H 5 10 ↔ ¬p.D 6 10 ∧ ¬p.H 6 10 ∧ ¬p.H 5 9 ∧ ¬p.E 5 10 :=
  w.mixed 5 10 rfl
private theorem E5_11 (w : Blocked p) : p.E 5 11 ↔ ¬p.E 6 11 ∧ ¬p.E 5 10 ∧ ¬p.H 5 10 :=
  w.ordinary 5 11 rfl
private theorem H5_11 (w : Blocked p) : p.H 5 11 ↔ ¬p.D 6 11 ∧ ¬p.H 6 11 ∧ ¬p.H 5 10 ∧ ¬p.E 5 11 :=
  w.mixed 5 11 rfl
private theorem E5_12 (w : Blocked p) : ¬p.E 5 12 :=
  w.ordinary 5 12 rfl
private theorem H5_12 (w : Blocked p) : p.H 5 12 ↔ ¬p.D 6 12 ∧ ¬p.H 6 12 ∧ ¬p.H 5 11 ∧ ¬p.E 5 12 :=
  w.mixed 5 12 rfl
private theorem E5_13 (w : Blocked p) : p.E 5 13 ↔ ¬p.E 6 13 ∧ ¬p.E 5 12 ∧ ¬p.H 5 12 :=
  w.ordinary 5 13 rfl
private theorem D4_2 (w : Blocked p) : p.D 4 2 ↔ ¬p.D 5 2 ∧ ¬p.D 4 1 ∧ ¬p.H 4 2 :=
  w.diagonal 4 2 rfl
private theorem E4_3 (w : Blocked p) : p.E 4 3 ↔ ¬p.E 5 3 ∧ ¬p.E 4 2 ∧ ¬p.H 4 2 :=
  w.ordinary 4 3 rfl
private theorem D4_3 (w : Blocked p) : p.D 4 3 ↔ ¬p.D 5 3 ∧ ¬p.D 4 2 ∧ ¬p.H 4 3 :=
  w.diagonal 4 3 rfl
private theorem E4_4 (w : Blocked p) : p.E 4 4 ↔ ¬p.E 5 4 ∧ ¬p.E 4 3 ∧ ¬p.H 4 3 :=
  w.ordinary 4 4 rfl
private theorem D4_4 (w : Blocked p) : ¬p.D 4 4 :=
  w.diagonal 4 4 rfl
private theorem E4_5 (w : Blocked p) : p.E 4 5 ↔ ¬p.E 5 5 ∧ ¬p.E 4 4 ∧ ¬p.H 4 4 :=
  w.ordinary 4 5 rfl
private theorem H4_5 (w : Blocked p) : p.H 4 5 ↔ ¬p.D 5 5 ∧ ¬p.H 5 5 ∧ ¬p.H 4 4 ∧ ¬p.E 4 5 :=
  w.mixed 4 5 rfl
private theorem D4_5 (w : Blocked p) : p.D 4 5 ↔ ¬p.D 5 5 ∧ ¬p.D 4 4 ∧ ¬p.H 4 5 :=
  w.diagonal 4 5 rfl
private theorem E4_6 (w : Blocked p) : p.E 4 6 ↔ ¬p.E 5 6 ∧ ¬p.E 4 5 ∧ ¬p.H 4 5 :=
  w.ordinary 4 6 rfl
private theorem H4_6 (w : Blocked p) : p.H 4 6 ↔ ¬p.D 5 6 ∧ ¬p.H 5 6 ∧ ¬p.H 4 5 ∧ ¬p.E 4 6 :=
  w.mixed 4 6 rfl
private theorem D4_6 (w : Blocked p) : ¬p.D 4 6 :=
  w.diagonal 4 6 rfl
private theorem E4_7 (w : Blocked p) : p.E 4 7 ↔ ¬p.E 5 7 ∧ ¬p.E 4 6 ∧ ¬p.H 4 6 :=
  w.ordinary 4 7 rfl
private theorem H4_7 (w : Blocked p) : p.H 4 7 ↔ ¬p.D 5 7 ∧ ¬p.H 5 7 ∧ ¬p.H 4 6 ∧ ¬p.E 4 7 :=
  w.mixed 4 7 rfl
private theorem E4_8 (w : Blocked p) : p.E 4 8 ↔ ¬p.E 5 8 ∧ ¬p.E 4 7 ∧ ¬p.H 4 7 :=
  w.ordinary 4 8 rfl
private theorem H4_8 (w : Blocked p) : p.H 4 8 ↔ ¬p.D 5 8 ∧ ¬p.H 5 8 ∧ ¬p.H 4 7 ∧ ¬p.E 4 8 :=
  w.mixed 4 8 rfl
private theorem D4_8 (w : Blocked p) : ¬p.D 4 8 :=
  w.diagonal 4 8 rfl
private theorem E4_9 (w : Blocked p) : p.E 4 9 ↔ ¬p.E 5 9 ∧ ¬p.E 4 8 ∧ ¬p.H 4 8 :=
  w.ordinary 4 9 rfl
private theorem H4_9 (w : Blocked p) : p.H 4 9 ↔ ¬p.D 5 9 ∧ ¬p.H 5 9 ∧ ¬p.H 4 8 ∧ ¬p.E 4 9 :=
  w.mixed 4 9 rfl
private theorem D4_9 (w : Blocked p) : p.D 4 9 ↔ ¬p.D 5 9 ∧ ¬p.D 4 8 ∧ ¬p.H 4 9 :=
  w.diagonal 4 9 rfl
private theorem E4_10 (w : Blocked p) : ¬p.E 4 10 :=
  w.ordinary 4 10 rfl
private theorem H4_10 (w : Blocked p) : p.H 4 10 ↔ ¬p.D 5 10 ∧ ¬p.H 5 10 ∧ ¬p.H 4 9 ∧ ¬p.E 4 10 :=
  w.mixed 4 10 rfl
private theorem E4_11 (w : Blocked p) : p.E 4 11 ↔ ¬p.E 5 11 ∧ ¬p.E 4 10 ∧ ¬p.H 4 10 :=
  w.ordinary 4 11 rfl
private theorem E3_2 (w : Blocked p) : ¬p.E 3 2 :=
  w.ordinary 3 2 rfl
private theorem H3_2 (w : Blocked p) : p.H 3 2 ↔ ¬p.D 4 2 ∧ ¬p.H 4 2 ∧ ¬p.H 3 1 ∧ ¬p.E 3 2 :=
  w.mixed 3 2 rfl
private theorem D3_2 (w : Blocked p) : p.D 3 2 ↔ ¬p.D 4 2 ∧ ¬p.D 3 1 ∧ ¬p.H 3 2 :=
  w.diagonal 3 2 rfl
private theorem H3_3 (w : Blocked p) : p.H 3 3 ↔ ¬p.D 4 3 ∧ ¬p.H 4 3 ∧ ¬p.H 3 2 ∧ ¬p.E 3 3 :=
  w.mixed 3 3 rfl
private theorem E3_4 (w : Blocked p) : ¬p.E 3 4 :=
  w.ordinary 3 4 rfl
private theorem H3_4 (w : Blocked p) : p.H 3 4 ↔ ¬p.D 4 4 ∧ ¬p.H 4 4 ∧ ¬p.H 3 3 ∧ ¬p.E 3 4 :=
  w.mixed 3 4 rfl
private theorem D3_4 (w : Blocked p) : p.D 3 4 ↔ ¬p.D 4 4 ∧ ¬p.D 3 3 ∧ ¬p.H 3 4 :=
  w.diagonal 3 4 rfl
private theorem E3_5 (w : Blocked p) : p.E 3 5 ↔ ¬p.E 4 5 ∧ ¬p.E 3 4 ∧ ¬p.H 3 4 :=
  w.ordinary 3 5 rfl
private theorem H3_5 (w : Blocked p) : p.H 3 5 ↔ ¬p.D 4 5 ∧ ¬p.H 4 5 ∧ ¬p.H 3 4 ∧ ¬p.E 3 5 :=
  w.mixed 3 5 rfl
private theorem D3_5 (w : Blocked p) : p.D 3 5 ↔ ¬p.D 4 5 ∧ ¬p.D 3 4 ∧ ¬p.H 3 5 :=
  w.diagonal 3 5 rfl
private theorem E3_6 (w : Blocked p) : ¬p.E 3 6 :=
  w.ordinary 3 6 rfl
private theorem H3_6 (w : Blocked p) : p.H 3 6 ↔ ¬p.D 4 6 ∧ ¬p.H 4 6 ∧ ¬p.H 3 5 ∧ ¬p.E 3 6 :=
  w.mixed 3 6 rfl
private theorem D3_6 (w : Blocked p) : p.D 3 6 ↔ ¬p.D 4 6 ∧ ¬p.D 3 5 ∧ ¬p.H 3 6 :=
  w.diagonal 3 6 rfl
private theorem E3_7 (w : Blocked p) : p.E 3 7 ↔ ¬p.E 4 7 ∧ ¬p.E 3 6 ∧ ¬p.H 3 6 :=
  w.ordinary 3 7 rfl
private theorem H3_7 (w : Blocked p) : p.H 3 7 ↔ ¬p.D 4 7 ∧ ¬p.H 4 7 ∧ ¬p.H 3 6 ∧ ¬p.E 3 7 :=
  w.mixed 3 7 rfl
private theorem D3_7 (w : Blocked p) : p.D 3 7 ↔ ¬p.D 4 7 ∧ ¬p.D 3 6 ∧ ¬p.H 3 7 :=
  w.diagonal 3 7 rfl
private theorem E3_8 (w : Blocked p) : ¬p.E 3 8 :=
  w.ordinary 3 8 rfl
private theorem H3_8 (w : Blocked p) : p.H 3 8 ↔ ¬p.D 4 8 ∧ ¬p.H 4 8 ∧ ¬p.H 3 7 ∧ ¬p.E 3 8 :=
  w.mixed 3 8 rfl
private theorem D3_8 (w : Blocked p) : p.D 3 8 ↔ ¬p.D 4 8 ∧ ¬p.D 3 7 ∧ ¬p.H 3 8 :=
  w.diagonal 3 8 rfl
private theorem E3_9 (w : Blocked p) : p.E 3 9 ↔ ¬p.E 4 9 ∧ ¬p.E 3 8 ∧ ¬p.H 3 8 :=
  w.ordinary 3 9 rfl
private theorem D3_9 (w : Blocked p) : p.D 3 9 ↔ ¬p.D 4 9 ∧ ¬p.D 3 8 ∧ ¬p.H 3 9 :=
  w.diagonal 3 9 rfl
private theorem E3_10 (w : Blocked p) : ¬p.E 3 10 :=
  w.ordinary 3 10 rfl
private theorem E3_11 (w : Blocked p) : p.E 3 11 ↔ ¬p.E 4 11 ∧ ¬p.E 3 10 ∧ ¬p.H 3 10 :=
  w.ordinary 3 11 rfl
private theorem E2_3 (w : Blocked p) : p.E 2 3 ↔ ¬p.E 3 3 ∧ ¬p.E 2 2 ∧ ¬p.H 2 2 :=
  w.ordinary 2 3 rfl
private theorem H2_3 (w : Blocked p) : p.H 2 3 ↔ ¬p.D 3 3 ∧ ¬p.H 3 3 ∧ ¬p.H 2 2 ∧ ¬p.E 2 3 :=
  w.mixed 2 3 rfl
private theorem E2_4 (w : Blocked p) : p.E 2 4 ↔ ¬p.E 3 4 ∧ ¬p.E 2 3 ∧ ¬p.H 2 3 :=
  w.ordinary 2 4 rfl
private theorem E2_5 (w : Blocked p) : p.E 2 5 ↔ ¬p.E 3 5 ∧ ¬p.E 2 4 ∧ ¬p.H 2 4 :=
  w.ordinary 2 5 rfl
private theorem H2_5 (w : Blocked p) : p.H 2 5 ↔ ¬p.D 3 5 ∧ ¬p.H 3 5 ∧ ¬p.H 2 4 ∧ ¬p.E 2 5 :=
  w.mixed 2 5 rfl
private theorem E2_6 (w : Blocked p) : p.E 2 6 ↔ ¬p.E 3 6 ∧ ¬p.E 2 5 ∧ ¬p.H 2 5 :=
  w.ordinary 2 6 rfl
private theorem H2_6 (w : Blocked p) : p.H 2 6 ↔ ¬p.D 3 6 ∧ ¬p.H 3 6 ∧ ¬p.H 2 5 ∧ ¬p.E 2 6 :=
  w.mixed 2 6 rfl
private theorem E2_7 (w : Blocked p) : p.E 2 7 ↔ ¬p.E 3 7 ∧ ¬p.E 2 6 ∧ ¬p.H 2 6 :=
  w.ordinary 2 7 rfl
private theorem H2_7 (w : Blocked p) : p.H 2 7 ↔ ¬p.D 3 7 ∧ ¬p.H 3 7 ∧ ¬p.H 2 6 ∧ ¬p.E 2 7 :=
  w.mixed 2 7 rfl
private theorem E2_8 (w : Blocked p) : p.E 2 8 ↔ ¬p.E 3 8 ∧ ¬p.E 2 7 ∧ ¬p.H 2 7 :=
  w.ordinary 2 8 rfl
private theorem E2_9 (w : Blocked p) : p.E 2 9 ↔ ¬p.E 3 9 ∧ ¬p.E 2 8 ∧ ¬p.H 2 8 :=
  w.ordinary 2 9 rfl
private theorem H2_9 (w : Blocked p) : p.H 2 9 ↔ ¬p.D 3 9 ∧ ¬p.H 3 9 ∧ ¬p.H 2 8 ∧ ¬p.E 2 9 :=
  w.mixed 2 9 rfl
private theorem E2_10 (w : Blocked p) : p.E 2 10 ↔ ¬p.E 3 10 ∧ ¬p.E 2 9 ∧ ¬p.H 2 9 :=
  w.ordinary 2 10 rfl
private theorem T9_4 (w : Blocked p) : p.T 9 4 ↔ ¬p.T 10 4 ∧ ¬p.T 9 3 ∧ ¬p.E 9 13 :=
  w.observation 9 4 rfl
private theorem T8_3 (w : Blocked p) : p.T 8 3 ↔ ¬p.T 9 3 ∧ ¬p.T 8 2 ∧ ¬p.E 8 11 :=
  w.observation 8 3 rfl
private theorem T8_4 (w : Blocked p) : p.T 8 4 ↔ ¬p.T 9 4 ∧ ¬p.T 8 3 ∧ ¬p.E 8 12 :=
  w.observation 8 4 rfl
private theorem T8_5 (w : Blocked p) : p.T 8 5 ↔ ¬p.T 9 5 ∧ ¬p.T 8 4 ∧ ¬p.E 8 13 :=
  w.observation 8 5 rfl
private theorem T8_6 (w : Blocked p) : p.T 8 6 ↔ ¬p.T 9 6 ∧ ¬p.T 8 5 ∧ ¬p.E 8 14 :=
  w.observation 8 6 rfl
private theorem T8_8 (w : Blocked p) : p.T 8 8 ↔ ¬p.T 9 8 ∧ ¬p.T 8 7 ∧ ¬p.E 8 16 :=
  w.observation 8 8 rfl
private theorem T7_3 (w : Blocked p) : p.T 7 3 ↔ ¬p.T 8 3 ∧ ¬p.T 7 2 ∧ ¬p.E 7 10 :=
  w.observation 7 3 rfl
private theorem T7_4 (w : Blocked p) : p.T 7 4 ↔ ¬p.T 8 4 ∧ ¬p.T 7 3 ∧ ¬p.E 7 11 :=
  w.observation 7 4 rfl
private theorem T7_5 (w : Blocked p) : p.T 7 5 ↔ ¬p.T 8 5 ∧ ¬p.T 7 4 ∧ ¬p.E 7 12 :=
  w.observation 7 5 rfl
private theorem T7_6 (w : Blocked p) : p.T 7 6 ↔ ¬p.T 8 6 ∧ ¬p.T 7 5 ∧ ¬p.E 7 13 :=
  w.observation 7 6 rfl
private theorem T7_7 (w : Blocked p) : p.T 7 7 ↔ ¬p.T 8 7 ∧ ¬p.T 7 6 ∧ ¬p.E 7 14 :=
  w.observation 7 7 rfl
private theorem T7_8 (w : Blocked p) : p.T 7 8 ↔ ¬p.T 8 8 ∧ ¬p.T 7 7 ∧ ¬p.E 7 15 :=
  w.observation 7 8 rfl
private theorem T6_2 (w : Blocked p) : p.T 6 2 ↔ ¬p.T 7 2 ∧ ¬p.T 6 1 ∧ ¬p.E 6 8 :=
  w.observation 6 2 rfl
private theorem T6_3 (w : Blocked p) : p.T 6 3 ↔ ¬p.T 7 3 ∧ ¬p.T 6 2 ∧ ¬p.E 6 9 :=
  w.observation 6 3 rfl
private theorem T6_4 (w : Blocked p) : p.T 6 4 ↔ ¬p.T 7 4 ∧ ¬p.T 6 3 ∧ ¬p.E 6 10 :=
  w.observation 6 4 rfl
private theorem T6_5 (w : Blocked p) : p.T 6 5 ↔ ¬p.T 7 5 ∧ ¬p.T 6 4 ∧ ¬p.E 6 11 :=
  w.observation 6 5 rfl
private theorem T6_6 (w : Blocked p) : p.T 6 6 ↔ ¬p.T 7 6 ∧ ¬p.T 6 5 ∧ ¬p.E 6 12 :=
  w.observation 6 6 rfl
private theorem T6_7 (w : Blocked p) : p.T 6 7 ↔ ¬p.T 7 7 ∧ ¬p.T 6 6 ∧ ¬p.E 6 13 :=
  w.observation 6 7 rfl
private theorem T6_8 (w : Blocked p) : p.T 6 8 ↔ ¬p.T 7 8 ∧ ¬p.T 6 7 ∧ ¬p.E 6 14 :=
  w.observation 6 8 rfl
private theorem T5_3 (w : Blocked p) : p.T 5 3 ↔ ¬p.T 6 3 ∧ ¬p.T 5 2 ∧ ¬p.E 5 8 :=
  w.observation 5 3 rfl
private theorem T5_4 (w : Blocked p) : p.T 5 4 ↔ ¬p.T 6 4 ∧ ¬p.T 5 3 ∧ ¬p.E 5 9 :=
  w.observation 5 4 rfl
private theorem T5_5 (w : Blocked p) : p.T 5 5 ↔ ¬p.T 6 5 ∧ ¬p.T 5 4 ∧ ¬p.E 5 10 :=
  w.observation 5 5 rfl
private theorem T5_6 (w : Blocked p) : p.T 5 6 ↔ ¬p.T 6 6 ∧ ¬p.T 5 5 ∧ ¬p.E 5 11 :=
  w.observation 5 6 rfl
private theorem T5_7 (w : Blocked p) : p.T 5 7 ↔ ¬p.T 6 7 ∧ ¬p.T 5 6 ∧ ¬p.E 5 12 :=
  w.observation 5 7 rfl
private theorem T5_8 (w : Blocked p) : p.T 5 8 ↔ ¬p.T 6 8 ∧ ¬p.T 5 7 ∧ ¬p.E 5 13 :=
  w.observation 5 8 rfl
private theorem T4_2 (w : Blocked p) : p.T 4 2 ↔ ¬p.T 5 2 ∧ ¬p.T 4 1 ∧ ¬p.E 4 6 :=
  w.observation 4 2 rfl
private theorem T4_3 (w : Blocked p) : p.T 4 3 ↔ ¬p.T 5 3 ∧ ¬p.T 4 2 ∧ ¬p.E 4 7 :=
  w.observation 4 3 rfl
private theorem T4_4 (w : Blocked p) : p.T 4 4 ↔ ¬p.T 5 4 ∧ ¬p.T 4 3 ∧ ¬p.E 4 8 :=
  w.observation 4 4 rfl
private theorem T4_5 (w : Blocked p) : p.T 4 5 ↔ ¬p.T 5 5 ∧ ¬p.T 4 4 ∧ ¬p.E 4 9 :=
  w.observation 4 5 rfl
private theorem T4_8 (w : Blocked p) : p.T 4 8 ↔ ¬p.T 5 8 ∧ ¬p.T 4 7 ∧ ¬p.E 4 12 :=
  w.observation 4 8 rfl
private theorem T3_3 (w : Blocked p) : p.T 3 3 ↔ ¬p.T 4 3 ∧ ¬p.T 3 2 ∧ ¬p.E 3 6 :=
  w.observation 3 3 rfl
private theorem T3_4 (w : Blocked p) : p.T 3 4 ↔ ¬p.T 4 4 ∧ ¬p.T 3 3 ∧ ¬p.E 3 7 :=
  w.observation 3 4 rfl
private theorem T3_5 (w : Blocked p) : p.T 3 5 ↔ ¬p.T 4 5 ∧ ¬p.T 3 4 ∧ ¬p.E 3 8 :=
  w.observation 3 5 rfl
private theorem T3_6 (w : Blocked p) : p.T 3 6 ↔ ¬p.T 4 6 ∧ ¬p.T 3 5 ∧ ¬p.E 3 9 :=
  w.observation 3 6 rfl
private theorem T3_7 (w : Blocked p) : p.T 3 7 ↔ ¬p.T 4 7 ∧ ¬p.T 3 6 ∧ ¬p.E 3 10 :=
  w.observation 3 7 rfl
private theorem T3_8 (w : Blocked p) : p.T 3 8 ↔ ¬p.T 4 8 ∧ ¬p.T 3 7 ∧ ¬p.E 3 11 :=
  w.observation 3 8 rfl
private theorem T2_4 (w : Blocked p) : p.T 2 4 ↔ ¬p.T 3 4 ∧ ¬p.T 2 3 ∧ ¬p.E 2 6 :=
  w.observation 2 4 rfl
private theorem T2_5 (w : Blocked p) : p.T 2 5 ↔ ¬p.T 3 5 ∧ ¬p.T 2 4 ∧ ¬p.E 2 7 :=
  w.observation 2 5 rfl
private theorem T2_6 (w : Blocked p) : p.T 2 6 ↔ ¬p.T 3 6 ∧ ¬p.T 2 5 ∧ ¬p.E 2 8 :=
  w.observation 2 6 rfl
private theorem T2_8 (w : Blocked p) : p.T 2 8 ↔ ¬p.T 3 8 ∧ ¬p.T 2 7 ∧ ¬p.E 2 10 :=
  w.observation 2 8 rfl

private theorem s376 (w : Blocked p) : ¬p.E 12 12 → ¬p.E 12 11 → ¬p.H 12 11 → False :=
  fun a0 a1 a2 =>
  a0 ((E12_12 w).mpr ⟨(E13_12 w), a1, a2⟩)

private theorem s377 (w : Blocked p) : ¬p.E 12 14 → ¬p.E 12 13 → ¬p.H 12 13 → False :=
  fun a0 a1 a2 =>
  a0 ((E12_14 w).mpr ⟨(E13_14 w), a1, a2⟩)

private theorem s378 (w : Blocked p) : ¬p.H 11 8 → ¬p.H 12 8 → ¬p.H 11 7 → False :=
  fun a0 a1 a2 =>
  a0 ((H11_8 w).mpr ⟨(D12_8 w), a1, a2, (E11_8 w)⟩)

private theorem s379 (w : Blocked p) : ¬p.D 11 8 → ¬p.D 11 7 → ¬p.H 11 8 → False :=
  fun a0 a1 a2 =>
  a0 ((D11_8 w).mpr ⟨(D12_8 w), a1, a2⟩)

private theorem s380 (w : Blocked p) : ¬p.E 11 9 → ¬p.E 12 9 → ¬p.H 11 8 → False :=
  fun a0 a1 a2 =>
  a0 ((E11_9 w).mpr ⟨a1, (E11_8 w), a2⟩)

private theorem s381 (w : Blocked p) : ¬p.H 11 10 → ¬p.H 12 10 → ¬p.H 11 9 → False :=
  fun a0 a1 a2 =>
  a0 ((H11_10 w).mpr ⟨(D12_10 w), a1, a2, (E11_10 w)⟩)

private theorem s382 (w : Blocked p) : ¬p.D 11 10 → ¬p.D 11 9 → ¬p.H 11 10 → False :=
  fun a0 a1 a2 =>
  a0 ((D11_10 w).mpr ⟨(D12_10 w), a1, a2⟩)

private theorem s383 (w : Blocked p) : ¬p.E 11 11 → ¬p.E 12 11 → ¬p.H 11 10 → False :=
  fun a0 a1 a2 =>
  a0 ((E11_11 w).mpr ⟨a1, (E11_10 w), a2⟩)

private theorem s384 (w : Blocked p) : ¬p.H 11 12 → ¬p.H 12 12 → ¬p.H 11 11 → False :=
  fun a0 a1 a2 =>
  a0 ((H11_12 w).mpr ⟨(D12_12 w), a1, a2, (E11_12 w)⟩)

private theorem s385 (w : Blocked p) : ¬p.H 11 14 → ¬p.H 12 14 → ¬p.H 11 13 → False :=
  fun a0 a1 a2 =>
  a0 ((H11_14 w).mpr ⟨(D12_14 w), a1, a2, (E11_14 w)⟩)

private theorem s386 (w : Blocked p) : ¬p.E 10 10 → ¬p.E 10 9 → ¬p.H 10 9 → False :=
  fun a0 a1 a2 =>
  a0 ((E10_10 w).mpr ⟨(E11_10 w), a1, a2⟩)

private theorem s387 (w : Blocked p) : ¬p.E 10 12 → ¬p.E 10 11 → ¬p.H 10 11 → False :=
  fun a0 a1 a2 =>
  a0 ((E10_12 w).mpr ⟨(E11_12 w), a1, a2⟩)

private theorem s388 (w : Blocked p) : ¬p.H 9 8 → ¬p.H 10 8 → ¬p.H 9 7 → False :=
  fun a0 a1 a2 =>
  a0 ((H9_8 w).mpr ⟨(D10_8 w), a1, a2, (E9_8 w)⟩)

private theorem s389 (w : Blocked p) : ¬p.D 9 8 → ¬p.D 9 7 → ¬p.H 9 8 → False :=
  fun a0 a1 a2 =>
  a0 ((D9_8 w).mpr ⟨(D10_8 w), a1, a2⟩)

private theorem s390 (w : Blocked p) : ¬p.E 9 9 → ¬p.E 10 9 → ¬p.H 9 8 → False :=
  fun a0 a1 a2 =>
  a0 ((E9_9 w).mpr ⟨a1, (E9_8 w), a2⟩)

private theorem s391 (w : Blocked p) : ¬p.H 9 10 → ¬p.H 10 10 → ¬p.H 9 9 → False :=
  fun a0 a1 a2 =>
  a0 ((H9_10 w).mpr ⟨(D10_10 w), a1, a2, (E9_10 w)⟩)

private theorem s392 (w : Blocked p) : ¬p.D 9 10 → ¬p.D 9 9 → ¬p.H 9 10 → False :=
  fun a0 a1 a2 =>
  a0 ((D9_10 w).mpr ⟨(D10_10 w), a1, a2⟩)

private theorem s393 (w : Blocked p) : ¬p.E 9 11 → ¬p.E 10 11 → ¬p.H 9 10 → False :=
  fun a0 a1 a2 =>
  a0 ((E9_11 w).mpr ⟨a1, (E9_10 w), a2⟩)

private theorem s394 (w : Blocked p) : ¬p.H 9 12 → ¬p.H 10 12 → ¬p.H 9 11 → False :=
  fun a0 a1 a2 =>
  a0 ((H9_12 w).mpr ⟨(D10_12 w), a1, a2, (E9_12 w)⟩)

private theorem s395 (w : Blocked p) : ¬p.D 9 12 → ¬p.D 9 11 → ¬p.H 9 12 → False :=
  fun a0 a1 a2 =>
  a0 ((D9_12 w).mpr ⟨(D10_12 w), a1, a2⟩)

private theorem s396 (w : Blocked p) : ¬p.E 9 13 → ¬p.E 10 13 → ¬p.H 9 12 → False :=
  fun a0 a1 a2 =>
  a0 ((E9_13 w).mpr ⟨a1, (E9_12 w), a2⟩)

private theorem s397 (w : Blocked p) : ¬p.H 8 8 → ¬p.D 9 8 → ¬p.H 9 8 → ¬p.H 8 7 → False :=
  fun a0 a1 a2 a3 =>
  a0 ((H8_8 w).mpr ⟨a1, a2, a3, (E8_8 w)⟩)

private theorem s398 (w : Blocked p) : ¬p.E 8 9 → ¬p.E 9 9 → ¬p.H 8 8 → False :=
  fun a0 a1 a2 =>
  a0 ((E8_9 w).mpr ⟨a1, (E8_8 w), a2⟩)

private theorem s399 (w : Blocked p) : ¬p.E 8 10 → ¬p.E 8 9 → ¬p.H 8 9 → False :=
  fun a0 a1 a2 =>
  a0 ((E8_10 w).mpr ⟨(E9_10 w), a1, a2⟩)

private theorem s400 (w : Blocked p) : ¬p.E 8 12 → ¬p.E 8 11 → ¬p.H 8 11 → False :=
  fun a0 a1 a2 =>
  a0 ((E8_12 w).mpr ⟨(E9_12 w), a1, a2⟩)

private theorem s401 (w : Blocked p) : ¬p.E 8 14 → ¬p.E 8 13 → ¬p.H 8 13 → False :=
  fun a0 a1 a2 =>
  a0 ((E8_14 w).mpr ⟨(E9_14 w), a1, a2⟩)

private theorem s402 (w : Blocked p) : ¬p.E 8 16 → ¬p.E 8 15 → ¬p.H 8 15 → False :=
  fun a0 a1 a2 =>
  a0 ((E8_16 w).mpr ⟨(E9_16 w), a1, a2⟩)

private theorem s403 (w : Blocked p) : ¬p.H 7 8 → ¬p.D 8 8 → ¬p.H 8 8 → ¬p.H 7 7 → False :=
  fun a0 a1 a2 a3 =>
  a0 ((H7_8 w).mpr ⟨a1, a2, a3, (E7_8 w)⟩)

private theorem s404 (w : Blocked p) : ¬p.E 7 9 → ¬p.E 8 9 → ¬p.H 7 8 → False :=
  fun a0 a1 a2 =>
  a0 ((E7_9 w).mpr ⟨a1, (E7_8 w), a2⟩)

private theorem s405 (w : Blocked p) : ¬p.H 7 10 → ¬p.H 8 10 → ¬p.H 7 9 → False :=
  fun a0 a1 a2 =>
  a0 ((H7_10 w).mpr ⟨(D8_10 w), a1, a2, (E7_10 w)⟩)

private theorem s406 (w : Blocked p) : ¬p.D 7 10 → ¬p.D 7 9 → ¬p.H 7 10 → False :=
  fun a0 a1 a2 =>
  a0 ((D7_10 w).mpr ⟨(D8_10 w), a1, a2⟩)

private theorem s407 (w : Blocked p) : ¬p.E 7 11 → ¬p.E 8 11 → ¬p.H 7 10 → False :=
  fun a0 a1 a2 =>
  a0 ((E7_11 w).mpr ⟨a1, (E7_10 w), a2⟩)

private theorem s408 (w : Blocked p) : ¬p.H 7 12 → ¬p.H 8 12 → ¬p.H 7 11 → False :=
  fun a0 a1 a2 =>
  a0 ((H7_12 w).mpr ⟨(D8_12 w), a1, a2, (E7_12 w)⟩)

private theorem s409 (w : Blocked p) : ¬p.H 7 14 → ¬p.H 8 14 → ¬p.H 7 13 → False :=
  fun a0 a1 a2 =>
  a0 ((H7_14 w).mpr ⟨(D8_14 w), a1, a2, (E7_14 w)⟩)

private theorem s410 (w : Blocked p) : ¬p.D 6 7 → ¬p.D 7 7 → ¬p.H 6 7 → False :=
  fun a0 a1 a2 =>
  a0 ((D6_7 w).mpr ⟨a1, (D6_6 w), a2⟩)

private theorem s411 (w : Blocked p) : ¬p.E 6 8 → ¬p.E 6 7 → ¬p.H 6 7 → False :=
  fun a0 a1 a2 =>
  a0 ((E6_8 w).mpr ⟨(E7_8 w), a1, a2⟩)

private theorem s412 (w : Blocked p) : ¬p.D 6 9 → ¬p.D 7 9 → ¬p.H 6 9 → False :=
  fun a0 a1 a2 =>
  a0 ((D6_9 w).mpr ⟨a1, (D6_8 w), a2⟩)

private theorem s413 (w : Blocked p) : ¬p.E 6 12 → ¬p.E 6 11 → ¬p.H 6 11 → False :=
  fun a0 a1 a2 =>
  a0 ((E6_12 w).mpr ⟨(E7_12 w), a1, a2⟩)

private theorem s414 (w : Blocked p) : ¬p.E 6 14 → ¬p.E 6 13 → ¬p.H 6 13 → False :=
  fun a0 a1 a2 =>
  a0 ((E6_14 w).mpr ⟨(E7_14 w), a1, a2⟩)

private theorem s415 (w : Blocked p) : ¬p.H 5 6 → ¬p.H 6 6 → ¬p.H 5 5 → False :=
  fun a0 a1 a2 =>
  a0 ((H5_6 w).mpr ⟨(D6_6 w), a1, a2, (E5_6 w)⟩)

private theorem s416 (w : Blocked p) : ¬p.D 5 6 → ¬p.D 5 5 → ¬p.H 5 6 → False :=
  fun a0 a1 a2 =>
  a0 ((D5_6 w).mpr ⟨(D6_6 w), a1, a2⟩)

private theorem s417 (w : Blocked p) : ¬p.H 5 8 → ¬p.H 6 8 → ¬p.H 5 7 → False :=
  fun a0 a1 a2 =>
  a0 ((H5_8 w).mpr ⟨(D6_8 w), a1, a2, (E5_8 w)⟩)

private theorem s418 (w : Blocked p) : ¬p.E 5 9 → ¬p.E 6 9 → ¬p.H 5 8 → False :=
  fun a0 a1 a2 =>
  a0 ((E5_9 w).mpr ⟨a1, (E5_8 w), a2⟩)

private theorem s419 (w : Blocked p) : ¬p.H 5 10 → ¬p.H 6 10 → ¬p.H 5 9 → False :=
  fun a0 a1 a2 =>
  a0 ((H5_10 w).mpr ⟨(D6_10 w), a1, a2, (E5_10 w)⟩)

private theorem s420 (w : Blocked p) : ¬p.E 5 11 → ¬p.E 6 11 → ¬p.H 5 10 → False :=
  fun a0 a1 a2 =>
  a0 ((E5_11 w).mpr ⟨a1, (E5_10 w), a2⟩)

private theorem s421 (w : Blocked p) : ¬p.H 5 12 → ¬p.H 6 12 → ¬p.H 5 11 → False :=
  fun a0 a1 a2 =>
  a0 ((H5_12 w).mpr ⟨(D6_12 w), a1, a2, (E5_12 w)⟩)

private theorem s422 (w : Blocked p) : ¬p.E 4 4 → ¬p.E 4 3 → ¬p.H 4 3 → False :=
  fun a0 a1 a2 =>
  a0 ((E4_4 w).mpr ⟨(E5_4 w), a1, a2⟩)

private theorem s423 (w : Blocked p) : ¬p.E 4 6 → ¬p.E 4 5 → ¬p.H 4 5 → False :=
  fun a0 a1 a2 =>
  a0 ((E4_6 w).mpr ⟨(E5_6 w), a1, a2⟩)

private theorem s424 (w : Blocked p) : ¬p.E 4 8 → ¬p.E 4 7 → ¬p.H 4 7 → False :=
  fun a0 a1 a2 =>
  a0 ((E4_8 w).mpr ⟨(E5_8 w), a1, a2⟩)

private theorem s425 (w : Blocked p) : ¬p.E 4 11 → ¬p.E 5 11 → ¬p.H 4 10 → False :=
  fun a0 a1 a2 =>
  a0 ((E4_11 w).mpr ⟨a1, (E4_10 w), a2⟩)

private theorem s426 (w : Blocked p) : ¬p.H 3 2 → ¬p.D 4 2 → ¬p.H 4 2 → ¬p.H 3 1 → False :=
  fun a0 a1 a2 a3 =>
  a0 ((H3_2 w).mpr ⟨a1, a2, a3, (E3_2 w)⟩)

private theorem s427 (w : Blocked p) : ¬p.H 3 4 → ¬p.H 4 4 → ¬p.H 3 3 → False :=
  fun a0 a1 a2 =>
  a0 ((H3_4 w).mpr ⟨(D4_4 w), a1, a2, (E3_4 w)⟩)

private theorem s428 (w : Blocked p) : ¬p.E 3 5 → ¬p.E 4 5 → ¬p.H 3 4 → False :=
  fun a0 a1 a2 =>
  a0 ((E3_5 w).mpr ⟨a1, (E3_4 w), a2⟩)

private theorem s429 (w : Blocked p) : ¬p.H 3 6 → ¬p.H 4 6 → ¬p.H 3 5 → False :=
  fun a0 a1 a2 =>
  a0 ((H3_6 w).mpr ⟨(D4_6 w), a1, a2, (E3_6 w)⟩)

private theorem s430 (w : Blocked p) : ¬p.D 3 6 → ¬p.D 3 5 → ¬p.H 3 6 → False :=
  fun a0 a1 a2 =>
  a0 ((D3_6 w).mpr ⟨(D4_6 w), a1, a2⟩)

private theorem s431 (w : Blocked p) : ¬p.E 3 7 → ¬p.E 4 7 → ¬p.H 3 6 → False :=
  fun a0 a1 a2 =>
  a0 ((E3_7 w).mpr ⟨a1, (E3_6 w), a2⟩)

private theorem s432 (w : Blocked p) : ¬p.H 3 8 → ¬p.H 4 8 → ¬p.H 3 7 → False :=
  fun a0 a1 a2 =>
  a0 ((H3_8 w).mpr ⟨(D4_8 w), a1, a2, (E3_8 w)⟩)

private theorem s433 (w : Blocked p) : ¬p.E 3 9 → ¬p.E 4 9 → ¬p.H 3 8 → False :=
  fun a0 a1 a2 =>
  a0 ((E3_9 w).mpr ⟨a1, (E3_8 w), a2⟩)

private theorem s434 (w : Blocked p) : ¬p.E 2 4 → ¬p.E 2 3 → ¬p.H 2 3 → False :=
  fun a0 a1 a2 =>
  a0 ((E2_4 w).mpr ⟨(E3_4 w), a1, a2⟩)

private theorem s435 (w : Blocked p) : ¬p.E 2 6 → ¬p.E 2 5 → ¬p.H 2 5 → False :=
  fun a0 a1 a2 =>
  a0 ((E2_6 w).mpr ⟨(E3_6 w), a1, a2⟩)

private theorem s436 (w : Blocked p) : ¬p.E 2 8 → ¬p.E 2 7 → ¬p.H 2 7 → False :=
  fun a0 a1 a2 =>
  a0 ((E2_8 w).mpr ⟨(E3_8 w), a1, a2⟩)

private theorem s437 (w : Blocked p) : ¬p.E 2 10 → ¬p.E 2 9 → ¬p.H 2 9 → False :=
  fun a0 a1 a2 =>
  a0 ((E2_10 w).mpr ⟨(E3_10 w), a1, a2⟩)

private theorem s438 (w : Blocked p) : ¬p.T 7 3 → ¬p.T 8 3 → ¬p.T 7 2 → False :=
  fun a0 a1 a2 =>
  a0 ((T7_3 w).mpr ⟨a1, a2, (E7_10 w)⟩)

private theorem s439 (w : Blocked p) : ¬p.T 7 5 → ¬p.T 8 5 → ¬p.T 7 4 → False :=
  fun a0 a1 a2 =>
  a0 ((T7_5 w).mpr ⟨a1, a2, (E7_12 w)⟩)

private theorem s440 (w : Blocked p) : ¬p.T 5 5 → ¬p.T 6 5 → ¬p.T 5 4 → False :=
  fun a0 a1 a2 =>
  a0 ((T5_5 w).mpr ⟨a1, a2, (E5_10 w)⟩)

private theorem s441 (w : Blocked p) : ¬p.T 3 5 → ¬p.T 4 5 → ¬p.T 3 4 → False :=
  fun a0 a1 a2 =>
  a0 ((T3_5 w).mpr ⟨a1, a2, (E3_8 w)⟩)

private theorem s442 (w : Blocked p) : p.T 3 4 → False :=
  fun a0 =>
  ((T2_4 w).mp w.left).1 a0

private theorem s443 (w : Blocked p) : p.E 2 6 → False :=
  fun a0 =>
  ((T2_4 w).mp w.left).2.2 a0

private theorem s444 (w : Blocked p) : p.T 2 5 → False :=
  fun a0 =>
  ((T2_5 w).mp a0).2.1 w.left

private theorem s445 (w : Blocked p) : p.T 3 8 → False :=
  fun a0 =>
  ((T2_8 w).mp w.right).1 a0

private theorem s446 (w : Blocked p) : p.E 2 10 → False :=
  fun a0 =>
  ((T2_8 w).mp w.right).2.2 a0

private theorem s447 (w : Blocked p) : p.H 2 6 → ¬p.E 6 8 → ¬p.E 5 9 → ¬p.E 4 9 → p.H 2 9 → False :=
  fun a0 a1 a2 a3 a4 =>
  have v0 : ¬p.H 3 9 := fun h => ((H2_9 w).mp a4).2.1 h
  have v1 : ¬p.D 3 9 := fun h => ((H2_9 w).mp a4).1 h
  have v2 : ¬p.D 3 6 := fun h => ((H2_6 w).mp a0).1 h
  have v3 : ¬p.H 3 6 := fun h => ((H2_6 w).mp a0).2.1 h
  have v4 : p.D 3 5 := Classical.byContradiction (fun h => s430 w v2 h v3)
  have v5 : ¬p.H 3 5 := fun h => ((D3_5 w).mp v4).2.2 h
  have v6 : p.H 4 6 := Classical.byContradiction (fun h => s429 w v3 h v5)
  have v7 : ¬p.D 5 6 := fun h => ((H4_6 w).mp v6).1 h
  have v8 : ¬p.H 5 6 := fun h => ((H4_6 w).mp v6).2.1 h
  have v9 : ¬p.E 4 7 := fun h => ((E4_7 w).mp h).2.2 v6
  have v10 : ¬p.H 4 7 := fun h => ((H4_7 w).mp h).2.2.1 v6
  have v11 : p.D 5 5 := Classical.byContradiction (fun h => s416 w v7 h v8)
  have v12 : p.E 4 8 := Classical.byContradiction (fun h => s424 w h v9 v10)
  have v13 : p.E 3 7 := Classical.byContradiction (fun h => s431 w h v9 v3)
  have v14 : ¬p.H 5 5 := fun h => ((D5_5 w).mp v11).2.2 h
  have v15 : ¬p.H 4 8 := fun h => ((H4_8 w).mp h).2.2.2 v12
  have v16 : ¬p.H 3 7 := fun h => ((H3_7 w).mp h).2.2.2 v13
  have v17 : p.H 6 6 := Classical.byContradiction (fun h => s415 w v8 h v14)
  have v18 : p.H 3 8 := Classical.byContradiction (fun h => s432 w h v15 v16)
  have v19 : ¬p.E 6 7 := fun h => ((E6_7 w).mp h).2.2 v17
  have v20 : ¬p.D 3 8 := fun h => ((D3_8 w).mp h).2.2 v18
  have v21 : p.H 6 7 := Classical.byContradiction (fun h => s411 w a1 v19 h)
  have v22 : p.D 4 9 := Classical.byContradiction (fun h => v1 ((D3_9 w).mpr ⟨h, v20, v0⟩))
  have v23 : ¬p.H 5 7 := fun h => ((H5_7 w).mp h).2.1 v21
  have v24 : ¬p.D 5 9 := fun h => ((D4_9 w).mp v22).1 h
  have v25 : ¬p.H 4 9 := fun h => ((D4_9 w).mp v22).2.2 h
  have v26 : p.H 5 9 := Classical.byContradiction (fun h => v25 ((H4_9 w).mpr ⟨v24, h, v15, a3⟩))
  have v27 : ¬p.H 5 8 := fun h => ((H5_9 w).mp v26).2.2.1 h
  have v28 : p.E 6 9 := Classical.byContradiction (fun h => s418 w a2 h v27)
  have v29 : p.H 6 8 := Classical.byContradiction (fun h => s417 w v27 h v23)
  ((E6_9 w).mp v28).2.2 v29

private theorem s448 (w : Blocked p) : ¬p.H 2 6 → p.E 2 8 → False :=
  fun a0 a1 =>
  have v0 : ¬p.E 2 6 := fun h => s443 w h
  have v1 : ¬p.H 2 7 := fun h => ((E2_8 w).mp a1).2.2 h
  have v2 : ¬p.E 2 7 := fun h => ((E2_8 w).mp a1).2.1 h
  have v3 : p.E 3 7 := Classical.byContradiction (fun h => v2 ((E2_7 w).mpr ⟨h, v0, a0⟩))
  have v4 : ¬p.H 3 6 := fun h => ((E3_7 w).mp v3).2.2 h
  have v5 : ¬p.H 3 7 := fun h => ((H3_7 w).mp h).2.2.2 v3
  have v6 : p.D 3 7 := Classical.byContradiction (fun h => v1 ((H2_7 w).mpr ⟨h, v5, a0, v2⟩))
  have v7 : ¬p.D 3 6 := fun h => ((D3_7 w).mp v6).2.1 h
  have v8 : p.D 3 5 := Classical.byContradiction (fun h => s430 w v7 h v4)
  have v9 : p.H 2 5 := Classical.byContradiction (fun h => a0 ((H2_6 w).mpr ⟨v7, v4, h, v0⟩))
  ((H2_5 w).mp v9).1 v8

private theorem s449 (w : Blocked p) : ¬p.E 4 9 → p.E 2 8 → False :=
  fun a0 a1 =>
  have v0 : ¬p.E 2 10 := fun h => s446 w h
  have v1 : ¬p.E 2 9 := fun h => ((E2_9 w).mp h).2.1 a1
  have v2 : p.H 2 9 := Classical.byContradiction (fun h => s437 w v0 v1 h)
  have v3 : ¬p.D 3 9 := fun h => ((H2_9 w).mp v2).1 h
  have v4 : ¬p.H 3 9 := fun h => ((H2_9 w).mp v2).2.1 h
  have v5 : p.H 2 6 := Classical.byContradiction (fun h => s448 w h a1)
  have v6 : ¬p.H 3 6 := fun h => ((H2_6 w).mp v5).2.1 h
  have v7 : ¬p.D 3 6 := fun h => ((H2_6 w).mp v5).1 h
  have v8 : p.D 3 5 := Classical.byContradiction (fun h => s430 w v7 h v6)
  have v9 : ¬p.H 3 5 := fun h => ((D3_5 w).mp v8).2.2 h
  have v10 : p.H 4 6 := Classical.byContradiction (fun h => s429 w v6 h v9)
  have v11 : ¬p.E 4 7 := fun h => ((E4_7 w).mp h).2.2 v10
  have v12 : p.E 3 7 := Classical.byContradiction (fun h => s431 w h v11 v6)
  have v13 : ¬p.H 3 7 := fun h => ((H3_7 w).mp h).2.2.2 v12
  have v14 : ¬p.H 4 7 := fun h => ((H4_7 w).mp h).2.2.1 v10
  have v15 : p.E 4 8 := Classical.byContradiction (fun h => s424 w h v11 v14)
  have v16 : ¬p.H 4 8 := fun h => ((H4_8 w).mp h).2.2.2 v15
  have v17 : p.H 3 8 := Classical.byContradiction (fun h => s432 w h v16 v13)
  have v18 : ¬p.D 3 8 := fun h => ((D3_8 w).mp h).2.2 v17
  have v19 : p.D 4 9 := Classical.byContradiction (fun h => v3 ((D3_9 w).mpr ⟨h, v18, v4⟩))
  have v20 : ¬p.H 4 9 := fun h => ((D4_9 w).mp v19).2.2 h
  have v21 : ¬p.D 5 9 := fun h => ((D4_9 w).mp v19).1 h
  have v22 : p.H 5 9 := Classical.byContradiction (fun h => v20 ((H4_9 w).mpr ⟨v21, h, v16, a0⟩))
  have v23 : ¬p.H 5 8 := fun h => ((H5_9 w).mp v22).2.2.1 h
  have v24 : ¬p.E 5 9 := fun h => ((H5_9 w).mp v22).2.2.2 h
  have v25 : p.E 6 9 := Classical.byContradiction (fun h => s418 w v24 h v23)
  have v26 : p.E 6 8 := Classical.byContradiction (fun h => s447 w v5 h v24 a0 v2)
  ((E6_9 w).mp v25).2.1 v26

private theorem s450 (w : Blocked p) : p.E 2 8 → False :=
  fun a0 =>
  have v0 : p.H 2 6 := Classical.byContradiction (fun h => s448 w h a0)
  have v1 : ¬p.D 3 6 := fun h => ((H2_6 w).mp v0).1 h
  have v2 : ¬p.H 3 6 := fun h => ((H2_6 w).mp v0).2.1 h
  have v3 : p.D 3 5 := Classical.byContradiction (fun h => s430 w v1 h v2)
  have v4 : ¬p.H 3 5 := fun h => ((D3_5 w).mp v3).2.2 h
  have v5 : p.H 4 6 := Classical.byContradiction (fun h => s429 w v2 h v4)
  have v6 : ¬p.E 4 7 := fun h => ((E4_7 w).mp h).2.2 v5
  have v7 : ¬p.H 4 7 := fun h => ((H4_7 w).mp h).2.2.1 v5
  have v8 : p.E 4 8 := Classical.byContradiction (fun h => s424 w h v6 v7)
  have v9 : p.E 4 9 := Classical.byContradiction (fun h => s449 w h a0)
  ((E4_9 w).mp v9).2.1 v8

private theorem s451 (w : Blocked p) : ¬p.T 3 6 → False :=
  fun a0 =>
  have v0 : ¬p.E 2 8 := fun h => s450 w h
  have v1 : ¬p.T 2 5 := fun h => s444 w h
  w.gap ((T2_6 w).mpr ⟨a0, v1, v0⟩)

private theorem s452 (w : Blocked p) : p.T 3 5 → False :=
  fun a0 =>
  have v0 : p.T 3 6 := Classical.byContradiction (fun h => s451 w h)
  ((T3_6 w).mp v0).2.1 a0

private theorem s453 (w : Blocked p) : p.E 3 9 → False :=
  fun a0 =>
  have v0 : p.T 3 6 := Classical.byContradiction (fun h => s451 w h)
  ((T3_6 w).mp v0).2.2 a0

private theorem s454 (w : Blocked p) : p.T 3 7 → False :=
  fun a0 =>
  have v0 : p.T 3 6 := Classical.byContradiction (fun h => s451 w h)
  ((T3_7 w).mp a0).2.1 v0

private theorem s455 (w : Blocked p) : ¬p.T 4 5 → False :=
  fun a0 =>
  have v0 : ¬p.T 3 5 := fun h => s452 w h
  have v1 : ¬p.T 3 4 := fun h => s442 w h
  s441 w v0 a0 v1

private theorem s456 (w : Blocked p) : p.T 5 5 → False :=
  fun a0 =>
  have v0 : p.T 4 5 := Classical.byContradiction (fun h => s455 w h)
  ((T4_5 w).mp v0).1 a0

private theorem s457 (w : Blocked p) : p.T 4 4 → False :=
  fun a0 =>
  have v0 : p.T 4 5 := Classical.byContradiction (fun h => s455 w h)
  ((T4_5 w).mp v0).2.1 a0

private theorem s458 (w : Blocked p) : p.E 4 9 → False :=
  fun a0 =>
  have v0 : p.T 4 5 := Classical.byContradiction (fun h => s455 w h)
  ((T4_5 w).mp v0).2.2 a0

private theorem s459 (w : Blocked p) : ¬p.H 3 8 → False :=
  fun a0 =>
  have v0 : ¬p.E 4 9 := fun h => s458 w h
  have v1 : ¬p.E 3 9 := fun h => s453 w h
  s433 w v1 v0 a0

private theorem s460 (w : Blocked p) : p.H 4 8 → False :=
  fun a0 =>
  have v0 : p.H 3 8 := Classical.byContradiction (fun h => s459 w h)
  ((H3_8 w).mp v0).2.1 a0

private theorem s462 (w : Blocked p) : p.H 3 5 → ¬p.E 4 5 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 3 4 := fun h => ((H3_5 w).mp a0).2.2.1 h
  have v1 : ¬p.E 3 5 := fun h => ((H3_5 w).mp a0).2.2.2 h
  s428 w v1 a1 v0

private theorem s463 (w : Blocked p) : p.H 5 9 → False :=
  fun a0 =>
  have v0 : ¬p.E 4 9 := fun h => s458 w h
  have v1 : ¬p.H 4 8 := fun h => s460 w h
  have v2 : ¬p.T 4 4 := fun h => s457 w h
  have v3 : ¬p.T 3 4 := fun h => s442 w h
  have v4 : ¬p.T 5 5 := fun h => s456 w h
  have v5 : ¬p.D 6 9 := fun h => ((H5_9 w).mp a0).1 h
  have v6 : ¬p.H 5 8 := fun h => ((H5_9 w).mp a0).2.2.1 h
  have v7 : ¬p.E 5 9 := fun h => ((H5_9 w).mp a0).2.2.2 h
  have v8 : p.E 6 9 := Classical.byContradiction (fun h => s418 w v7 h v6)
  have v9 : p.E 4 8 := Classical.byContradiction (fun h => v0 ((E4_9 w).mpr ⟨v7, h, v1⟩))
  have v10 : ¬p.E 6 8 := fun h => ((E6_9 w).mp v8).2.1 h
  have v11 : ¬p.H 6 8 := fun h => ((E6_9 w).mp v8).2.2 h
  have v12 : ¬p.H 6 9 := fun h => ((H6_9 w).mp h).2.2.2 v8
  have v13 : ¬p.E 6 10 := fun h => ((E6_10 w).mp h).2.1 v8
  have v14 : ¬p.E 4 7 := fun h => ((E4_8 w).mp v9).2.1 h
  have v15 : p.H 5 7 := Classical.byContradiction (fun h => s417 w v6 v11 h)
  have v16 : p.D 7 9 := Classical.byContradiction (fun h => s412 w v5 h v12)
  have v17 : ¬p.H 6 7 := fun h => ((H5_7 w).mp v15).2.1 h
  have v18 : ¬p.H 5 6 := fun h => ((H5_7 w).mp v15).2.2.1 h
  have v19 : ¬p.E 5 7 := fun h => ((H5_7 w).mp v15).2.2.2 h
  have v20 : ¬p.H 7 9 := fun h => ((D7_9 w).mp v16).2.2 h
  have v21 : p.E 6 7 := Classical.byContradiction (fun h => s411 w v10 h v17)
  have v22 : ¬p.H 6 6 := fun h => ((E6_7 w).mp v21).2.2 h
  have v23 : p.H 5 5 := Classical.byContradiction (fun h => s415 w v18 v22 h)
  have v24 : ¬p.D 5 5 := fun h => ((D5_5 w).mp h).2.2 v23
  have v25 : p.D 5 6 := Classical.byContradiction (fun h => s416 w h v24 v18)
  have v26 : ¬p.H 4 6 := fun h => ((H4_6 w).mp h).1 v25
  have v27 : p.E 4 6 := Classical.byContradiction (fun h => v14 ((E4_7 w).mpr ⟨v19, h, v26⟩))
  have v28 : ¬p.E 4 5 := fun h => ((E4_6 w).mp v27).2.1 h
  have v29 : ¬p.T 4 2 := fun h => ((T4_2 w).mp h).2.2 v27
  have v30 : ¬p.H 3 5 := fun h => s462 w h v28
  have v31 : p.H 3 6 := Classical.byContradiction (fun h => s429 w h v26 v30)
  have v32 : ¬p.E 3 7 := fun h => ((E3_7 w).mp h).2.2 v31
  have v33 : p.T 3 3 := Classical.byContradiction (fun h => v3 ((T3_4 w).mpr ⟨v2, h, v32⟩))
  have v34 : ¬p.T 4 3 := fun h => ((T3_3 w).mp v33).1 h
  have v35 : p.T 5 3 := Classical.byContradiction (fun h => v34 ((T4_3 w).mpr ⟨h, v29, v14⟩))
  have v36 : ¬p.T 6 3 := fun h => ((T5_3 w).mp v35).1 h
  have v37 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 v35
  have v38 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v4 h v37)
  have v39 : ¬p.T 6 4 := fun h => ((T6_5 w).mp v38).2.1 h
  have v40 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v38).2.2 h
  have v41 : p.T 7 4 := Classical.byContradiction (fun h => v39 ((T6_4 w).mpr ⟨h, v36, v13⟩))
  have v42 : ¬p.E 7 11 := fun h => ((T7_4 w).mp v41).2.2 h
  have v43 : p.H 6 10 := Classical.byContradiction (fun h => v40 ((E6_11 w).mpr ⟨v42, v13, h⟩))
  have v44 : ¬p.H 7 10 := fun h => ((H6_10 w).mp v43).2.1 h
  have v45 : p.H 8 10 := Classical.byContradiction (fun h => s405 w v44 h v20)
  have v46 : p.E 8 11 := Classical.byContradiction (fun h => s407 w v42 h v44)
  ((E8_11 w).mp v46).2.2 v45

private theorem s467 (w : Blocked p) : p.E 4 8 → ¬p.E 4 6 → ¬p.H 4 6 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.E 4 7 := fun h => ((E4_8 w).mp a0).2.1 h
  have v1 : ¬p.H 4 7 := fun h => ((E4_8 w).mp a0).2.2 h
  have v2 : p.E 5 7 := Classical.byContradiction (fun h => v0 ((E4_7 w).mpr ⟨h, a1, a2⟩))
  have v3 : ¬p.H 5 6 := fun h => ((E5_7 w).mp v2).2.2 h
  have v4 : ¬p.H 5 7 := fun h => ((H5_7 w).mp h).2.2.2 v2
  have v5 : p.D 5 7 := Classical.byContradiction (fun h => v1 ((H4_7 w).mpr ⟨h, v4, a2, v0⟩))
  have v6 : ¬p.D 5 6 := fun h => ((D5_7 w).mp v5).2.1 h
  have v7 : p.D 5 5 := Classical.byContradiction (fun h => s416 w v6 h v3)
  have v8 : p.H 4 5 := Classical.byContradiction (fun h => a2 ((H4_6 w).mpr ⟨v6, v3, h, a1⟩))
  ((H4_5 w).mp v8).1 v7

private theorem s468 (w : Blocked p) : ¬p.E 4 8 → ¬p.T 4 3 → False :=
  fun a0 a1 =>
  have v0 : ¬p.E 4 9 := fun h => s458 w h
  have v1 : ¬p.H 4 8 := fun h => s460 w h
  have v2 : ¬p.T 4 4 := fun h => s457 w h
  have v3 : p.E 5 9 := Classical.byContradiction (fun h => v0 ((E4_9 w).mpr ⟨h, a0, v1⟩))
  have v4 : p.T 5 4 := Classical.byContradiction (fun h => v2 ((T4_4 w).mpr ⟨h, a1, a0⟩))
  ((T5_4 w).mp v4).2.2 v3

private theorem s469 (w : Blocked p) : ¬p.H 4 2 → ¬p.D 5 2 → ¬p.D 4 2 → ¬p.H 3 2 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : p.H 3 1 := Classical.byContradiction (fun h => s426 w a3 a2 a0 h)
  have v1 : p.D 4 1 := Classical.byContradiction (fun h => a2 ((D4_2 w).mpr ⟨a1, h, a0⟩))
  w.cornerNorth v0 v1

private theorem s470 (w : Blocked p) : p.H 8 12 → ¬p.E 9 13 → False :=
  fun a0 a1 =>
  have v0 : ¬p.D 9 12 := fun h => ((H8_12 w).mp a0).1 h
  have v1 : ¬p.H 9 12 := fun h => ((H8_12 w).mp a0).2.1 h
  have v2 : p.D 9 11 := Classical.byContradiction (fun h => s395 w v0 h v1)
  have v3 : p.E 10 13 := Classical.byContradiction (fun h => s396 w a1 h v1)
  have v4 : ¬p.H 9 11 := fun h => ((D9_11 w).mp v2).2.2 h
  have v5 : ¬p.H 10 12 := fun h => ((E10_13 w).mp v3).2.2 h
  s394 w v1 v5 v4

private theorem s471 (w : Blocked p) : p.H 7 11 → ¬p.E 8 11 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 7 10 := fun h => ((H7_11 w).mp a0).2.2.1 h
  have v1 : ¬p.E 7 11 := fun h => ((H7_11 w).mp a0).2.2.2 h
  s407 w v1 a1 v0

private theorem s472 (w : Blocked p) : ¬p.D 9 11 → ¬p.H 8 10 → ¬p.H 8 11 → ¬p.E 8 11 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : p.H 9 11 := Classical.byContradiction (fun h => a2 ((H8_11 w).mpr ⟨a0, h, a1, a3⟩))
  have v1 : ¬p.H 9 10 := fun h => ((H9_11 w).mp v0).2.2.1 h
  have v2 : ¬p.E 9 11 := fun h => ((H9_11 w).mp v0).2.2.2 h
  have v3 : p.E 10 11 := Classical.byContradiction (fun h => s393 w v2 h v1)
  have v4 : p.E 8 10 := Classical.byContradiction (fun h => a3 ((E8_11 w).mpr ⟨v2, h, a1⟩))
  have v5 : ¬p.H 10 10 := fun h => ((E10_11 w).mp v3).2.2 h
  have v6 : ¬p.E 8 9 := fun h => ((E8_10 w).mp v4).2.1 h
  have v7 : p.H 9 9 := Classical.byContradiction (fun h => s391 w v1 v5 h)
  have v8 : ¬p.H 9 8 := fun h => ((H9_9 w).mp v7).2.2.1 h
  have v9 : ¬p.E 9 9 := fun h => ((H9_9 w).mp v7).2.2.2 h
  have v10 : p.E 10 9 := Classical.byContradiction (fun h => s390 w v9 h v8)
  have v11 : p.H 8 8 := Classical.byContradiction (fun h => s398 w v6 v9 h)
  have v12 : ¬p.H 10 8 := fun h => ((E10_9 w).mp v10).2.2 h
  have v13 : ¬p.D 9 8 := fun h => ((H8_8 w).mp v11).1 h
  have v14 : p.H 9 7 := Classical.byContradiction (fun h => s388 w v8 v12 h)
  have v15 : p.D 9 7 := Classical.byContradiction (fun h => s389 w v13 h v8)
  ((D9_7 w).mp v15).2.2 v14

private theorem s473 (w : Blocked p) : p.H 7 10 → ¬p.D 7 11 → ¬p.H 8 11 → ¬p.E 8 11 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.H 7 11 := fun h => s471 w h a3
  have v1 : ¬p.H 8 10 := fun h => ((H7_10 w).mp a0).2.1 h
  have v2 : ¬p.D 7 10 := fun h => ((D7_10 w).mp h).2.2 a0
  have v3 : p.D 8 11 := Classical.byContradiction (fun h => a1 ((D7_11 w).mpr ⟨h, v2, v0⟩))
  have v4 : ¬p.D 9 11 := fun h => ((D8_11 w).mp v3).1 h
  s472 w v4 v1 a2 a3

private theorem s474 (w : Blocked p) : ¬p.H 9 8 → p.H 8 10 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 8 9 := fun h => ((H8_10 w).mp a1).2.2.1 h
  have v1 : ¬p.E 8 10 := fun h => ((H8_10 w).mp a1).2.2.2 h
  have v2 : p.E 8 9 := Classical.byContradiction (fun h => s399 w v1 h v0)
  have v3 : ¬p.H 8 8 := fun h => ((E8_9 w).mp v2).2.2 h
  have v4 : ¬p.H 9 10 := fun h => ((H8_10 w).mp a1).2.1 h
  have v5 : ¬p.D 9 10 := fun h => ((H8_10 w).mp a1).1 h
  have v6 : p.D 9 9 := Classical.byContradiction (fun h => s392 w v5 h v4)
  have v7 : ¬p.D 9 8 := fun h => ((D9_9 w).mp v6).2.1 h
  have v8 : p.D 9 7 := Classical.byContradiction (fun h => s389 w v7 h a0)
  have v9 : p.H 8 7 := Classical.byContradiction (fun h => s397 w v3 v7 a0 h)
  ((H8_7 w).mp v9).1 v8

private theorem s475 (w : Blocked p) : p.H 8 10 → p.H 8 13 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 9 13 := fun h => ((H8_13 w).mp a1).2.1 h
  have v1 : ¬p.D 9 13 := fun h => ((H8_13 w).mp a1).1 h
  have v2 : ¬p.H 9 10 := fun h => ((H8_10 w).mp a0).2.1 h
  have v3 : p.H 9 8 := Classical.byContradiction (fun h => s474 w h a0)
  have v4 : ¬p.H 9 9 := fun h => ((H9_9 w).mp h).2.2.1 v3
  have v5 : p.H 10 10 := Classical.byContradiction (fun h => s391 w v2 h v4)
  have v6 : ¬p.D 11 10 := fun h => ((H10_10 w).mp v5).1 h
  have v7 : ¬p.H 11 10 := fun h => ((H10_10 w).mp v5).2.1 h
  have v8 : ¬p.E 10 11 := fun h => ((E10_11 w).mp h).2.2 v5
  have v9 : ¬p.H 10 11 := fun h => ((H10_11 w).mp h).2.2.1 v5
  have v10 : p.D 11 9 := Classical.byContradiction (fun h => s382 w v6 h v7)
  have v11 : p.E 9 11 := Classical.byContradiction (fun h => s393 w h v8 v2)
  have v12 : p.E 10 12 := Classical.byContradiction (fun h => s387 w h v8 v9)
  have v13 : ¬p.H 11 9 := fun h => ((D11_9 w).mp v10).2.2 h
  have v14 : ¬p.H 9 11 := fun h => ((H9_11 w).mp h).2.2.2 v11
  have v15 : ¬p.H 10 12 := fun h => ((H10_12 w).mp h).2.2.2 v12
  have v16 : ¬p.E 10 13 := fun h => ((E10_13 w).mp h).2.1 v12
  have v17 : p.H 12 10 := Classical.byContradiction (fun h => s381 w v7 h v13)
  have v18 : p.H 9 12 := Classical.byContradiction (fun h => s394 w h v15 v14)
  have v19 : ¬p.E 12 11 := fun h => ((E12_11 w).mp h).2.2 v17
  have v20 : ¬p.H 12 11 := fun h => ((H12_11 w).mp h).2.2.1 v17
  have v21 : ¬p.D 9 12 := fun h => ((D9_12 w).mp h).2.2 v18
  have v22 : p.E 11 11 := Classical.byContradiction (fun h => s383 w h v19 v7)
  have v23 : p.E 12 12 := Classical.byContradiction (fun h => s376 w h v19 v20)
  have v24 : p.D 10 13 := Classical.byContradiction (fun h => v1 ((D9_13 w).mpr ⟨h, v21, v0⟩))
  have v25 : ¬p.H 11 11 := fun h => ((H11_11 w).mp h).2.2.2 v22
  have v26 : ¬p.H 12 12 := fun h => ((H12_12 w).mp h).2.2.2 v23
  have v27 : ¬p.D 11 13 := fun h => ((D10_13 w).mp v24).1 h
  have v28 : ¬p.H 10 13 := fun h => ((D10_13 w).mp v24).2.2 h
  have v29 : p.H 11 12 := Classical.byContradiction (fun h => s384 w h v26 v25)
  have v30 : p.H 11 13 := Classical.byContradiction (fun h => v28 ((H10_13 w).mpr ⟨v27, h, v15, v16⟩))
  ((H11_13 w).mp v30).2.2.1 v29

private theorem s476 (w : Blocked p) : ¬p.E 9 13 → p.H 8 13 → ¬p.E 6 14 → ¬p.E 8 13 → ¬p.H 7 8 → ¬p.E 6 11 → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have v0 : ¬p.H 8 10 := fun h => s475 w h a1
  have v1 : ¬p.D 8 13 := fun h => ((D8_13 w).mp h).2.2 a1
  have v2 : ¬p.H 8 12 := fun h => s470 w h a0
  have v3 : p.E 8 12 := Classical.byContradiction (fun h => a3 ((E8_13 w).mpr ⟨a0, h, v2⟩))
  have v4 : ¬p.E 8 11 := fun h => ((E8_12 w).mp v3).2.1 h
  have v5 : ¬p.H 8 11 := fun h => ((E8_12 w).mp v3).2.2 h
  have v6 : ¬p.H 7 11 := fun h => s471 w h v4
  have v7 : p.H 7 12 := Classical.byContradiction (fun h => s408 w h v2 v6)
  have v8 : ¬p.D 7 12 := fun h => ((D7_12 w).mp h).2.2 v7
  have v9 : ¬p.H 7 13 := fun h => ((H7_13 w).mp h).2.2.1 v7
  have v10 : p.D 7 13 := Classical.byContradiction (fun h => h ((D7_13 w).mpr ⟨v1, v8, v9⟩))
  have v11 : ¬p.H 6 13 := fun h => ((H6_13 w).mp h).1 v10
  have v12 : p.E 6 13 := Classical.byContradiction (fun h => s414 w a2 h v11)
  have v13 : ¬p.E 6 12 := fun h => ((E6_13 w).mp v12).2.1 h
  have v14 : p.H 6 11 := Classical.byContradiction (fun h => s413 w v13 a5 h)
  have v15 : ¬p.D 7 11 := fun h => ((H6_11 w).mp v14).1 h
  have v16 : ¬p.H 7 10 := fun h => s473 w h v15 v5 v4
  have v17 : p.H 7 9 := Classical.byContradiction (fun h => s405 w v16 v0 h)
  have v18 : p.D 9 11 := Classical.byContradiction (fun h => s472 w h v0 v5 v4)
  have v19 : ¬p.E 7 9 := fun h => ((H7_9 w).mp v17).2.2.2 h
  have v20 : ¬p.D 9 10 := fun h => ((D9_11 w).mp v18).2.1 h
  have v21 : p.E 8 9 := Classical.byContradiction (fun h => s404 w v19 h a4)
  have v22 : ¬p.H 8 9 := fun h => ((H8_9 w).mp h).2.2.2 v21
  have v23 : ¬p.E 8 10 := fun h => ((E8_10 w).mp h).2.1 v21
  have v24 : p.H 9 10 := Classical.byContradiction (fun h => v0 ((H8_10 w).mpr ⟨v20, h, v22, v23⟩))
  have v25 : p.E 9 11 := Classical.byContradiction (fun h => v4 ((E8_11 w).mpr ⟨h, v23, v0⟩))
  ((E9_11 w).mp v25).2.2 v24

private theorem s477 (w : Blocked p) : p.H 8 13 → ¬p.E 6 14 → ¬p.E 8 13 → ¬p.T 8 4 → ¬p.T 8 3 → ¬p.H 7 8 → ¬p.E 6 11 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 =>
  have v0 : ¬p.D 8 13 := fun h => ((D8_13 w).mp h).2.2 a0
  have v1 : ¬p.H 8 10 := fun h => s475 w h a0
  have v2 : p.E 9 13 := Classical.byContradiction (fun h => s476 w h a0 a1 a2 a5 a6)
  have v3 : ¬p.T 9 4 := fun h => ((T9_4 w).mp h).2.2 v2
  have v4 : p.E 8 12 := Classical.byContradiction (fun h => a3 ((T8_4 w).mpr ⟨v3, a4, h⟩))
  have v5 : ¬p.E 8 11 := fun h => ((E8_12 w).mp v4).2.1 h
  have v6 : ¬p.H 8 11 := fun h => ((E8_12 w).mp v4).2.2 h
  have v7 : ¬p.H 8 12 := fun h => ((H8_12 w).mp h).2.2.2 v4
  have v8 : ¬p.H 7 11 := fun h => s471 w h v5
  have v9 : p.D 9 11 := Classical.byContradiction (fun h => s472 w h v1 v6 v5)
  have v10 : p.H 7 12 := Classical.byContradiction (fun h => s408 w h v7 v8)
  have v11 : ¬p.D 9 10 := fun h => ((D9_11 w).mp v9).2.1 h
  have v12 : ¬p.D 7 12 := fun h => ((D7_12 w).mp h).2.2 v10
  have v13 : ¬p.H 7 13 := fun h => ((H7_13 w).mp h).2.2.1 v10
  have v14 : p.D 7 13 := Classical.byContradiction (fun h => h ((D7_13 w).mpr ⟨v0, v12, v13⟩))
  have v15 : ¬p.H 6 13 := fun h => ((H6_13 w).mp h).1 v14
  have v16 : p.E 6 13 := Classical.byContradiction (fun h => s414 w a1 h v15)
  have v17 : ¬p.E 6 12 := fun h => ((E6_13 w).mp v16).2.1 h
  have v18 : p.H 6 11 := Classical.byContradiction (fun h => s413 w v17 a6 h)
  have v19 : ¬p.D 7 11 := fun h => ((H6_11 w).mp v18).1 h
  have v20 : ¬p.H 7 10 := fun h => s473 w h v19 v6 v5
  have v21 : p.H 7 9 := Classical.byContradiction (fun h => s405 w v20 v1 h)
  have v22 : ¬p.E 7 9 := fun h => ((H7_9 w).mp v21).2.2.2 h
  have v23 : p.E 8 9 := Classical.byContradiction (fun h => s404 w v22 h a5)
  have v24 : ¬p.H 8 9 := fun h => ((H8_9 w).mp h).2.2.2 v23
  have v25 : ¬p.E 8 10 := fun h => ((E8_10 w).mp h).2.1 v23
  have v26 : p.H 9 10 := Classical.byContradiction (fun h => v1 ((H8_10 w).mpr ⟨v11, h, v24, v25⟩))
  have v27 : p.E 9 11 := Classical.byContradiction (fun h => v5 ((E8_11 w).mpr ⟨h, v25, v1⟩))
  ((E9_11 w).mp v27).2.2 v26

private theorem s478 (w : Blocked p) : p.H 8 12 → ¬p.T 8 4 → ¬p.T 8 3 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.E 8 12 := fun h => ((H8_12 w).mp a0).2.2.2 h
  have v1 : p.E 9 13 := Classical.byContradiction (fun h => s470 w a0 h)
  have v2 : p.T 9 4 := Classical.byContradiction (fun h => a1 ((T8_4 w).mpr ⟨h, a2, v0⟩))
  ((T9_4 w).mp v2).2.2 v1

private theorem s479 (w : Blocked p) : ¬p.E 8 12 → ¬p.E 8 13 → ¬p.T 8 4 → ¬p.T 8 3 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.H 8 12 := fun h => s478 w h a2 a3
  have v1 : p.E 9 13 := Classical.byContradiction (fun h => a1 ((E8_13 w).mpr ⟨h, a0, v0⟩))
  have v2 : p.T 9 4 := Classical.byContradiction (fun h => a2 ((T8_4 w).mpr ⟨h, a3, a0⟩))
  ((T9_4 w).mp v2).2.2 v1

private theorem s480 (w : Blocked p) : ¬p.H 8 10 → ¬p.D 9 10 → ¬p.H 7 10 → ¬p.E 8 11 → ¬p.H 7 8 → False :=
  fun a0 a1 a2 a3 a4 =>
  have v0 : p.H 7 9 := Classical.byContradiction (fun h => s405 w a2 a0 h)
  have v1 : ¬p.E 7 9 := fun h => ((H7_9 w).mp v0).2.2.2 h
  have v2 : p.E 8 9 := Classical.byContradiction (fun h => s404 w v1 h a4)
  have v3 : ¬p.H 8 9 := fun h => ((H8_9 w).mp h).2.2.2 v2
  have v4 : ¬p.E 8 10 := fun h => ((E8_10 w).mp h).2.1 v2
  have v5 : p.H 9 10 := Classical.byContradiction (fun h => a0 ((H8_10 w).mpr ⟨a1, h, v3, v4⟩))
  have v6 : p.E 9 11 := Classical.byContradiction (fun h => a3 ((E8_11 w).mpr ⟨h, v4, a0⟩))
  ((E9_11 w).mp v6).2.2 v5

private theorem s481 (w : Blocked p) : p.H 12 14 → ¬p.E 12 13 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 12 13 := fun h => ((H12_14 w).mp a0).2.2.1 h
  have v1 : ¬p.E 12 14 := fun h => ((H12_14 w).mp a0).2.2.2 h
  s377 w v1 a1 v0

private theorem s482 (w : Blocked p) : p.D 9 11 → ¬p.H 7 10 → ¬p.H 9 15 → ¬p.D 9 15 → ¬p.H 8 13 → ¬p.E 8 11 → ¬p.H 8 12 → ¬p.E 8 13 → ¬p.H 7 8 → False :=
  fun a0 a1 a2 a3 a4 a5 a6 a7 a8 =>
  have v0 : ¬p.D 9 10 := fun h => ((D9_11 w).mp a0).2.1 h
  have v1 : ¬p.H 9 11 := fun h => ((D9_11 w).mp a0).2.2 h
  have v2 : p.H 8 10 := Classical.byContradiction (fun h => s480 w h v0 a1 a5 a8)
  have v3 : ¬p.H 9 10 := fun h => ((H8_10 w).mp v2).2.1 h
  have v4 : p.H 9 8 := Classical.byContradiction (fun h => s474 w h v2)
  have v5 : ¬p.H 9 9 := fun h => ((H9_9 w).mp h).2.2.1 v4
  have v6 : p.H 10 10 := Classical.byContradiction (fun h => s391 w v3 h v5)
  have v7 : ¬p.D 11 10 := fun h => ((H10_10 w).mp v6).1 h
  have v8 : ¬p.H 11 10 := fun h => ((H10_10 w).mp v6).2.1 h
  have v9 : ¬p.E 10 11 := fun h => ((E10_11 w).mp h).2.2 v6
  have v10 : ¬p.H 10 11 := fun h => ((H10_11 w).mp h).2.2.1 v6
  have v11 : p.D 11 9 := Classical.byContradiction (fun h => s382 w v7 h v8)
  have v12 : p.E 10 12 := Classical.byContradiction (fun h => s387 w h v9 v10)
  have v13 : ¬p.H 11 9 := fun h => ((D11_9 w).mp v11).2.2 h
  have v14 : ¬p.H 10 12 := fun h => ((H10_12 w).mp h).2.2.2 v12
  have v15 : p.H 12 10 := Classical.byContradiction (fun h => s381 w v8 h v13)
  have v16 : p.H 9 12 := Classical.byContradiction (fun h => s394 w h v14 v1)
  have v17 : ¬p.E 12 11 := fun h => ((E12_11 w).mp h).2.2 v15
  have v18 : ¬p.H 12 11 := fun h => ((H12_11 w).mp h).2.2.1 v15
  have v19 : ¬p.H 9 13 := fun h => ((H9_13 w).mp h).2.2.1 v16
  have v20 : p.E 11 11 := Classical.byContradiction (fun h => s383 w h v17 v8)
  have v21 : p.E 12 12 := Classical.byContradiction (fun h => s376 w h v17 v18)
  have v22 : p.D 9 13 := Classical.byContradiction (fun h => a4 ((H8_13 w).mpr ⟨h, v19, a6, a7⟩))
  have v23 : ¬p.H 11 11 := fun h => ((H11_11 w).mp h).2.2.2 v20
  have v24 : ¬p.H 12 12 := fun h => ((H12_12 w).mp h).2.2.2 v21
  have v25 : ¬p.E 12 13 := fun h => ((E12_13 w).mp h).2.1 v21
  have v26 : ¬p.D 10 13 := fun h => ((D9_13 w).mp v22).1 h
  have v27 : ¬p.D 9 14 := fun h => ((D9_14 w).mp h).2.1 v22
  have v28 : p.H 11 12 := Classical.byContradiction (fun h => s384 w h v24 v23)
  have v29 : p.D 10 15 := Classical.byContradiction (fun h => a3 ((D9_15 w).mpr ⟨h, v27, a2⟩))
  have v30 : ¬p.H 11 13 := fun h => ((H11_13 w).mp h).2.2.1 v28
  have v31 : ¬p.D 10 14 := fun h => ((D10_15 w).mp v29).2.1 h
  have v32 : ¬p.H 12 14 := fun h => s481 w h v25
  have v33 : p.H 11 14 := Classical.byContradiction (fun h => s385 w h v32 v30)
  have v34 : ¬p.D 11 14 := fun h => ((D11_14 w).mp h).2.2 v33
  have v35 : ¬p.H 10 14 := fun h => ((H10_14 w).mp h).2.1 v33
  v31 ((D10_14 w).mpr ⟨v34, v26, v35⟩)

private theorem s483 (w : Blocked p) : p.T 6 8 → p.T 7 3 → ¬p.H 7 8 → p.T 6 5 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.T 8 3 := fun h => ((T7_3 w).mp a1).1 h
  have v1 : ¬p.T 7 5 := fun h => ((T6_5 w).mp a3).1 h
  have v2 : ¬p.T 7 4 := fun h => ((T7_4 w).mp h).2.1 a1
  have v3 : p.T 8 5 := Classical.byContradiction (fun h => s439 w v1 h v2)
  have v4 : ¬p.T 8 4 := fun h => ((T8_5 w).mp v3).2.1 h
  have v5 : ¬p.H 8 12 := fun h => s478 w h v4 v0
  have v6 : ¬p.E 8 13 := fun h => ((T8_5 w).mp v3).2.2 h
  have v7 : p.E 8 12 := Classical.byContradiction (fun h => s479 w h v6 v4 v0)
  have v8 : ¬p.E 8 11 := fun h => ((E8_12 w).mp v7).2.1 h
  have v9 : ¬p.H 7 11 := fun h => s471 w h v8
  have v10 : p.H 7 12 := Classical.byContradiction (fun h => s408 w h v5 v9)
  have v11 : ¬p.H 7 13 := fun h => ((H7_13 w).mp h).2.2.1 v10
  have v12 : ¬p.E 7 13 := fun h => ((E7_13 w).mp h).2.2 v10
  have v13 : ¬p.H 8 11 := fun h => ((E8_12 w).mp v7).2.2 h
  have v14 : ¬p.T 6 6 := fun h => ((T6_6 w).mp h).2.1 a3
  have v15 : ¬p.E 6 11 := fun h => ((T6_5 w).mp a3).2.2 h
  have v16 : ¬p.T 7 8 := fun h => ((T6_8 w).mp a0).1 h
  have v17 : ¬p.T 6 7 := fun h => ((T6_8 w).mp a0).2.1 h
  have v18 : ¬p.E 6 14 := fun h => ((T6_8 w).mp a0).2.2 h
  have v19 : ¬p.H 8 13 := fun h => s477 w h v18 v6 v4 v0 a2 v15
  have v20 : p.E 8 14 := Classical.byContradiction (fun h => s401 w h v6 v19)
  have v21 : ¬p.H 8 14 := fun h => ((H8_14 w).mp h).2.2.2 v20
  have v22 : ¬p.E 8 15 := fun h => ((E8_15 w).mp h).2.1 v20
  have v23 : ¬p.T 8 6 := fun h => ((T8_6 w).mp h).2.2 v20
  have v24 : p.T 7 6 := Classical.byContradiction (fun h => h ((T7_6 w).mpr ⟨v23, v1, v12⟩))
  have v25 : p.H 7 14 := Classical.byContradiction (fun h => s409 w h v21 v11)
  have v26 : ¬p.T 7 7 := fun h => ((T7_7 w).mp h).2.1 v24
  have v27 : ¬p.E 7 15 := fun h => ((E7_15 w).mp h).2.2 v25
  have v28 : p.E 6 13 := Classical.byContradiction (fun h => v17 ((T6_7 w).mpr ⟨v26, v14, h⟩))
  have v29 : p.T 8 8 := Classical.byContradiction (fun h => v16 ((T7_8 w).mpr ⟨h, v26, v27⟩))
  have v30 : ¬p.E 6 12 := fun h => ((E6_13 w).mp v28).2.1 h
  have v31 : ¬p.E 8 16 := fun h => ((T8_8 w).mp v29).2.2 h
  have v32 : p.H 6 11 := Classical.byContradiction (fun h => s413 w v30 v15 h)
  have v33 : p.H 8 15 := Classical.byContradiction (fun h => s402 w v31 v22 h)
  have v34 : ¬p.D 7 11 := fun h => ((H6_11 w).mp v32).1 h
  have v35 : ¬p.D 9 15 := fun h => ((H8_15 w).mp v33).1 h
  have v36 : ¬p.H 9 15 := fun h => ((H8_15 w).mp v33).2.1 h
  have v37 : ¬p.H 7 10 := fun h => s473 w h v34 v13 v8
  have v38 : ¬p.D 9 11 := fun h => s482 w h v37 v36 v35 v19 v8 v5 v6 a2
  have v39 : p.H 8 10 := Classical.byContradiction (fun h => s472 w v38 h v13 v8)
  have v40 : ¬p.H 9 10 := fun h => ((H8_10 w).mp v39).2.1 h
  have v41 : p.H 9 8 := Classical.byContradiction (fun h => s474 w h v39)
  have v42 : ¬p.H 9 9 := fun h => ((H9_9 w).mp h).2.2.1 v41
  have v43 : p.H 10 10 := Classical.byContradiction (fun h => s391 w v40 h v42)
  have v44 : ¬p.D 11 10 := fun h => ((H10_10 w).mp v43).1 h
  have v45 : ¬p.H 11 10 := fun h => ((H10_10 w).mp v43).2.1 h
  have v46 : ¬p.E 10 11 := fun h => ((E10_11 w).mp h).2.2 v43
  have v47 : ¬p.H 10 11 := fun h => ((H10_11 w).mp h).2.2.1 v43
  have v48 : p.D 11 9 := Classical.byContradiction (fun h => s382 w v44 h v45)
  have v49 : p.E 9 11 := Classical.byContradiction (fun h => s393 w h v46 v40)
  have v50 : p.E 10 12 := Classical.byContradiction (fun h => s387 w h v46 v47)
  have v51 : ¬p.H 11 9 := fun h => ((D11_9 w).mp v48).2.2 h
  have v52 : ¬p.H 9 11 := fun h => ((H9_11 w).mp h).2.2.2 v49
  have v53 : ¬p.H 10 12 := fun h => ((H10_12 w).mp h).2.2.2 v50
  have v54 : p.H 12 10 := Classical.byContradiction (fun h => s381 w v45 h v51)
  have v55 : p.H 9 12 := Classical.byContradiction (fun h => s394 w h v53 v52)
  have v56 : ¬p.E 12 11 := fun h => ((E12_11 w).mp h).2.2 v54
  have v57 : ¬p.H 12 11 := fun h => ((H12_11 w).mp h).2.2.1 v54
  have v58 : ¬p.H 9 13 := fun h => ((H9_13 w).mp h).2.2.1 v55
  have v59 : p.E 11 11 := Classical.byContradiction (fun h => s383 w h v56 v45)
  have v60 : p.E 12 12 := Classical.byContradiction (fun h => s376 w h v56 v57)
  have v61 : p.D 9 13 := Classical.byContradiction (fun h => v19 ((H8_13 w).mpr ⟨h, v58, v5, v6⟩))
  have v62 : ¬p.H 11 11 := fun h => ((H11_11 w).mp h).2.2.2 v59
  have v63 : ¬p.H 12 12 := fun h => ((H12_12 w).mp h).2.2.2 v60
  have v64 : ¬p.E 12 13 := fun h => ((E12_13 w).mp h).2.1 v60
  have v65 : ¬p.D 10 13 := fun h => ((D9_13 w).mp v61).1 h
  have v66 : ¬p.D 9 14 := fun h => ((D9_14 w).mp h).2.1 v61
  have v67 : p.H 11 12 := Classical.byContradiction (fun h => s384 w h v63 v62)
  have v68 : ¬p.H 12 14 := fun h => s481 w h v64
  have v69 : p.D 10 15 := Classical.byContradiction (fun h => v35 ((D9_15 w).mpr ⟨h, v66, v36⟩))
  have v70 : ¬p.H 11 13 := fun h => ((H11_13 w).mp h).2.2.1 v67
  have v71 : p.H 11 14 := Classical.byContradiction (fun h => s385 w h v68 v70)
  have v72 : ¬p.D 10 14 := fun h => ((D10_15 w).mp v69).2.1 h
  have v73 : ¬p.D 11 14 := fun h => ((D11_14 w).mp h).2.2 v71
  have v74 : ¬p.H 10 14 := fun h => ((H10_14 w).mp h).2.1 v71
  v72 ((D10_14 w).mpr ⟨v73, v65, v74⟩)

private theorem s484 (w : Blocked p) : p.T 7 3 → ¬p.H 7 8 → p.T 5 3 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.H 5 9 := fun h => s463 w h
  have v1 : ¬p.T 5 5 := fun h => s456 w h
  have v2 : ¬p.T 3 7 := fun h => s454 w h
  have v3 : ¬p.T 3 8 := fun h => s445 w h
  have v4 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a2
  have v5 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v1 h v4)
  have v6 : ¬p.T 6 6 := fun h => ((T6_6 w).mp h).2.1 v5
  have v7 : ¬p.T 6 4 := fun h => ((T6_5 w).mp v5).2.1 h
  have v8 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v5).1 h
  have v9 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a2).1 h
  have v10 : ¬p.T 8 3 := fun h => ((T7_3 w).mp a0).1 h
  have v11 : ¬p.T 7 4 := fun h => ((T7_4 w).mp h).2.1 a0
  have v12 : p.T 8 5 := Classical.byContradiction (fun h => s439 w v8 h v11)
  have v13 : p.E 6 10 := Classical.byContradiction (fun h => v7 ((T6_4 w).mpr ⟨v11, v9, h⟩))
  have v14 : ¬p.T 8 4 := fun h => ((T8_5 w).mp v12).2.1 h
  have v15 : ¬p.E 8 13 := fun h => ((T8_5 w).mp v12).2.2 h
  have v16 : ¬p.H 6 10 := fun h => ((H6_10 w).mp h).2.2.2 v13
  have v17 : p.H 5 10 := Classical.byContradiction (fun h => s419 w h v16 v0)
  have v18 : ¬p.E 5 11 := fun h => ((E5_11 w).mp h).2.2 v17
  have v19 : ¬p.H 5 11 := fun h => ((H5_11 w).mp h).2.2.1 v17
  have v20 : ¬p.H 4 10 := fun h => ((H4_10 w).mp h).2.1 v17
  have v21 : p.T 5 6 := Classical.byContradiction (fun h => h ((T5_6 w).mpr ⟨v6, v1, v18⟩))
  have v22 : p.E 4 11 := Classical.byContradiction (fun h => s425 w h v18 v20)
  have v23 : ¬p.T 5 7 := fun h => ((T5_7 w).mp h).2.1 v21
  have v24 : ¬p.E 3 11 := fun h => ((E3_11 w).mp h).1 v22
  have v25 : p.T 4 8 := Classical.byContradiction (fun h => v3 ((T3_8 w).mpr ⟨h, v2, v24⟩))
  have v26 : ¬p.T 5 8 := fun h => ((T4_8 w).mp v25).1 h
  have v27 : ¬p.H 8 12 := fun h => s478 w h v14 v10
  have v28 : p.E 8 12 := Classical.byContradiction (fun h => s479 w h v15 v14 v10)
  have v29 : ¬p.E 8 11 := fun h => ((E8_12 w).mp v28).2.1 h
  have v30 : ¬p.H 7 11 := fun h => s471 w h v29
  have v31 : p.H 7 12 := Classical.byContradiction (fun h => s408 w h v27 v30)
  have v32 : ¬p.H 6 12 := fun h => ((H6_12 w).mp h).2.1 v31
  have v33 : p.H 5 12 := Classical.byContradiction (fun h => s421 w h v32 v19)
  have v34 : ¬p.E 5 13 := fun h => ((E5_13 w).mp h).2.2 v33
  have v35 : ¬p.T 6 8 := fun h => s483 w h a0 a1 v5
  v26 ((T5_8 w).mpr ⟨v35, v23, v34⟩)

private theorem s485 (w : Blocked p) : p.H 5 11 → ¬p.E 6 11 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 5 10 := fun h => ((H5_11 w).mp a0).2.2.1 h
  have v1 : ¬p.E 5 11 := fun h => ((H5_11 w).mp a0).2.2.2 h
  s420 w v1 a1 v0

private theorem s486 (w : Blocked p) : ¬p.E 8 11 → ¬p.H 7 12 → False :=
  fun a0 a1 =>
  have v0 : ¬p.H 7 11 := fun h => s471 w h a0
  have v1 : p.H 8 12 := Classical.byContradiction (fun h => s408 w a1 h v0)
  have v2 : ¬p.D 9 12 := fun h => ((H8_12 w).mp v1).1 h
  have v3 : ¬p.H 9 12 := fun h => ((H8_12 w).mp v1).2.1 h
  have v4 : ¬p.E 8 12 := fun h => ((H8_12 w).mp v1).2.2.2 h
  have v5 : p.D 9 11 := Classical.byContradiction (fun h => s395 w v2 h v3)
  have v6 : p.H 8 11 := Classical.byContradiction (fun h => s400 w v4 a0 h)
  ((H8_11 w).mp v6).1 v5

private theorem s487 (w : Blocked p) : p.T 8 4 → ¬p.T 7 5 → False :=
  fun a0 a1 =>
  have v0 : ¬p.T 8 5 := fun h => ((T8_5 w).mp h).2.1 a0
  have v1 : ¬p.T 7 4 := fun h => ((T7_4 w).mp h).1 a0
  s439 w a1 v0 v1

private theorem s488 (w : Blocked p) : ¬p.H 7 12 → p.T 5 3 → False :=
  fun a0 a1 =>
  have v0 : ¬p.T 5 5 := fun h => s456 w h
  have v1 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a1
  have v2 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v0 h v1)
  have v3 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v2).1 h
  have v4 : ¬p.T 8 4 := fun h => s487 w h v3
  have v5 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v2).2.2 h
  have v6 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a1).1 h
  have v7 : p.E 8 11 := Classical.byContradiction (fun h => s486 w h a0)
  have v8 : ¬p.H 8 10 := fun h => ((E8_11 w).mp v7).2.2 h
  have v9 : ¬p.E 8 12 := fun h => ((E8_12 w).mp h).2.1 v7
  have v10 : ¬p.E 7 11 := fun h => ((E7_11 w).mp h).1 v7
  have v11 : ¬p.T 8 3 := fun h => ((T8_3 w).mp h).2.2 v7
  have v12 : ¬p.H 8 12 := fun h => s478 w h v4 v11
  have v13 : p.E 8 13 := Classical.byContradiction (fun h => s479 w v9 h v4 v11)
  have v14 : p.H 7 11 := Classical.byContradiction (fun h => s408 w a0 v12 h)
  have v15 : ¬p.T 8 5 := fun h => ((T8_5 w).mp h).2.2 v13
  have v16 : ¬p.H 7 10 := fun h => ((H7_11 w).mp v14).2.2.1 h
  have v17 : p.T 7 4 := Classical.byContradiction (fun h => s439 w v3 v15 h)
  have v18 : p.H 7 9 := Classical.byContradiction (fun h => s405 w v16 v8 h)
  have v19 : ¬p.T 7 3 := fun h => ((T7_4 w).mp v17).2.1 h
  have v20 : ¬p.D 7 9 := fun h => ((D7_9 w).mp h).2.2 v18
  have v21 : p.T 7 2 := Classical.byContradiction (fun h => s438 w v19 v11 h)
  have v22 : p.D 7 10 := Classical.byContradiction (fun h => s406 w h v20 v16)
  have v23 : ¬p.T 6 2 := fun h => ((T6_2 w).mp h).1 v21
  have v24 : ¬p.H 6 10 := fun h => ((H6_10 w).mp h).1 v22
  have v25 : p.E 6 9 := Classical.byContradiction (fun h => v6 ((T6_3 w).mpr ⟨v19, v23, h⟩))
  have v26 : p.E 6 10 := Classical.byContradiction (fun h => v5 ((E6_11 w).mpr ⟨v10, h, v24⟩))
  ((E6_10 w).mp v26).2.1 v25

private theorem s489 (w : Blocked p) : ¬p.E 6 10 → ¬p.E 7 11 → ¬p.E 6 11 → False :=
  fun a0 a1 a2 =>
  have v0 : p.H 6 10 := Classical.byContradiction (fun h => a2 ((E6_11 w).mpr ⟨a1, a0, h⟩))
  have v1 : ¬p.D 7 10 := fun h => ((H6_10 w).mp v0).1 h
  have v2 : ¬p.H 7 10 := fun h => ((H6_10 w).mp v0).2.1 h
  have v3 : p.D 7 9 := Classical.byContradiction (fun h => s406 w v1 h v2)
  have v4 : p.E 8 11 := Classical.byContradiction (fun h => s407 w a1 h v2)
  have v5 : ¬p.H 7 9 := fun h => ((D7_9 w).mp v3).2.2 h
  have v6 : ¬p.H 8 10 := fun h => ((E8_11 w).mp v4).2.2 h
  s405 w v2 v6 v5

private theorem s490 (w : Blocked p) : p.T 7 4 → ¬p.T 8 3 → p.T 5 3 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.T 5 5 := fun h => s456 w h
  have v1 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a2
  have v2 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v0 h v1)
  have v3 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v2).2.2 h
  have v4 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a2).1 h
  have v5 : ¬p.T 7 3 := fun h => ((T7_4 w).mp a0).2.1 h
  have v6 : ¬p.E 7 11 := fun h => ((T7_4 w).mp a0).2.2 h
  have v7 : p.T 7 2 := Classical.byContradiction (fun h => s438 w v5 a1 h)
  have v8 : ¬p.T 6 2 := fun h => ((T6_2 w).mp h).1 v7
  have v9 : p.E 6 9 := Classical.byContradiction (fun h => v4 ((T6_3 w).mpr ⟨v5, v8, h⟩))
  have v10 : ¬p.E 6 10 := fun h => ((E6_10 w).mp h).2.1 v9
  s489 w v10 v6 v3

private theorem s491 (w : Blocked p) : ¬p.E 6 13 → ¬p.T 7 4 → p.T 5 3 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.T 3 8 := fun h => s445 w h
  have v1 : ¬p.T 3 7 := fun h => s454 w h
  have v2 : ¬p.H 5 9 := fun h => s463 w h
  have v3 : ¬p.T 5 5 := fun h => s456 w h
  have v4 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a2
  have v5 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v3 h v4)
  have v6 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v5).2.2 h
  have v7 : ¬p.H 5 11 := fun h => s485 w h v6
  have v8 : p.H 7 12 := Classical.byContradiction (fun h => s488 w h a2)
  have v9 : ¬p.H 6 12 := fun h => ((H6_12 w).mp h).2.1 v8
  have v10 : p.H 5 12 := Classical.byContradiction (fun h => s421 w h v9 v7)
  have v11 : ¬p.E 5 13 := fun h => ((E5_13 w).mp h).2.2 v10
  have v12 : ¬p.T 6 6 := fun h => ((T6_6 w).mp h).2.1 v5
  have v13 : ¬p.T 6 4 := fun h => ((T6_5 w).mp v5).2.1 h
  have v14 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a2).1 h
  have v15 : p.E 6 10 := Classical.byContradiction (fun h => v13 ((T6_4 w).mpr ⟨a1, v14, h⟩))
  have v16 : ¬p.H 6 10 := fun h => ((H6_10 w).mp h).2.2.2 v15
  have v17 : p.H 5 10 := Classical.byContradiction (fun h => s419 w h v16 v2)
  have v18 : ¬p.E 5 11 := fun h => ((E5_11 w).mp h).2.2 v17
  have v19 : p.T 5 6 := Classical.byContradiction (fun h => h ((T5_6 w).mpr ⟨v12, v3, v18⟩))
  have v20 : ¬p.T 5 7 := fun h => ((T5_7 w).mp h).2.1 v19
  have v21 : ¬p.H 4 10 := fun h => ((H4_10 w).mp h).2.1 v17
  have v22 : p.E 4 11 := Classical.byContradiction (fun h => s425 w h v18 v21)
  have v23 : ¬p.E 3 11 := fun h => ((E3_11 w).mp h).1 v22
  have v24 : p.T 4 8 := Classical.byContradiction (fun h => v0 ((T3_8 w).mpr ⟨h, v1, v23⟩))
  have v25 : ¬p.T 5 8 := fun h => ((T4_8 w).mp v24).1 h
  have v26 : p.T 6 8 := Classical.byContradiction (fun h => v25 ((T5_8 w).mpr ⟨h, v20, v11⟩))
  have v27 : ¬p.E 6 14 := fun h => ((T6_8 w).mp v26).2.2 h
  have v28 : ¬p.T 6 7 := fun h => ((T6_8 w).mp v26).2.1 h
  have v29 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v5).1 h
  have v30 : p.T 8 5 := Classical.byContradiction (fun h => s439 w v29 h a1)
  have v31 : ¬p.E 8 13 := fun h => ((T8_5 w).mp v30).2.2 h
  have v32 : ¬p.H 7 13 := fun h => ((H7_13 w).mp h).2.2.1 v8
  have v33 : ¬p.E 7 13 := fun h => ((E7_13 w).mp h).2.2 v8
  have v34 : ¬p.D 7 12 := fun h => ((D7_12 w).mp h).2.2 v8
  have v35 : p.H 6 13 := Classical.byContradiction (fun h => s414 w v27 a0 h)
  have v36 : p.T 7 7 := Classical.byContradiction (fun h => v28 ((T6_7 w).mpr ⟨h, v12, a0⟩))
  have v37 : ¬p.D 7 13 := fun h => ((H6_13 w).mp v35).1 h
  have v38 : ¬p.T 7 6 := fun h => ((T7_7 w).mp v36).2.1 h
  have v39 : p.D 8 13 := Classical.byContradiction (fun h => v37 ((D7_13 w).mpr ⟨h, v34, v32⟩))
  have v40 : p.T 8 6 := Classical.byContradiction (fun h => v38 ((T7_6 w).mpr ⟨h, v29, v33⟩))
  have v41 : ¬p.H 8 13 := fun h => ((D8_13 w).mp v39).2.2 h
  have v42 : ¬p.E 8 14 := fun h => ((T8_6 w).mp v40).2.2 h
  s401 w v42 v31 v41

private theorem s492 (w : Blocked p) : ¬p.T 7 3 → ¬p.E 6 9 → ¬p.T 8 3 → ¬p.T 6 3 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : p.T 7 2 := Classical.byContradiction (fun h => s438 w a0 a2 h)
  have v1 : p.T 6 2 := Classical.byContradiction (fun h => a3 ((T6_3 w).mpr ⟨a0, h, a1⟩))
  ((T6_2 w).mp v1).1 v0

private theorem s493 (w : Blocked p) : p.D 6 7 → p.H 3 6 → False :=
  fun a0 a1 =>
  have v0 : ¬p.T 3 4 := fun h => s442 w h
  have v1 : ¬p.T 4 4 := fun h => s457 w h
  have v2 : ¬p.E 3 7 := fun h => ((E3_7 w).mp h).2.2 a1
  have v3 : p.T 3 3 := Classical.byContradiction (fun h => v0 ((T3_4 w).mpr ⟨v1, h, v2⟩))
  have v4 : ¬p.T 4 3 := fun h => ((T3_3 w).mp v3).1 h
  have v5 : p.E 4 8 := Classical.byContradiction (fun h => s468 w h v4)
  have v6 : ¬p.H 4 7 := fun h => ((E4_8 w).mp v5).2.2 h
  have v7 : ¬p.E 4 7 := fun h => ((E4_8 w).mp v5).2.1 h
  have v8 : ¬p.H 4 6 := fun h => ((H3_6 w).mp a1).2.1 h
  have v9 : ¬p.H 5 7 := fun h => ((H5_7 w).mp h).1 a0
  have v10 : ¬p.D 5 7 := fun h => ((D5_7 w).mp h).1 a0
  v6 ((H4_7 w).mpr ⟨v10, v9, v8, v7⟩)

private theorem s494 (w : Blocked p) : ¬p.T 8 3 → ¬p.D 8 7 → p.T 5 3 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.T 5 5 := fun h => s456 w h
  have v1 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a2
  have v2 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v0 h v1)
  have v3 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v2).1 h
  have v4 : ¬p.T 8 4 := fun h => s487 w h v3
  have v5 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v2).2.2 h
  have v6 : ¬p.T 6 4 := fun h => ((T6_5 w).mp v2).2.1 h
  have v7 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a2).1 h
  have v8 : ¬p.T 7 4 := fun h => s490 w h a0 a2
  have v9 : p.T 8 5 := Classical.byContradiction (fun h => s439 w v3 h v8)
  have v10 : p.E 6 10 := Classical.byContradiction (fun h => v6 ((T6_4 w).mpr ⟨v8, v7, h⟩))
  have v11 : p.E 6 13 := Classical.byContradiction (fun h => s491 w h v8 a2)
  have v12 : ¬p.E 8 13 := fun h => ((T8_5 w).mp v9).2.2 h
  have v13 : ¬p.E 6 9 := fun h => ((E6_10 w).mp v10).2.1 h
  have v14 : ¬p.E 6 12 := fun h => ((E6_13 w).mp v11).2.1 h
  have v15 : p.E 8 12 := Classical.byContradiction (fun h => s479 w h v12 v4 a0)
  have v16 : p.T 7 3 := Classical.byContradiction (fun h => s492 w h v13 a0 v7)
  have v17 : p.H 6 11 := Classical.byContradiction (fun h => s413 w v14 v5 h)
  have v18 : ¬p.E 8 11 := fun h => ((E8_12 w).mp v15).2.1 h
  have v19 : ¬p.H 8 11 := fun h => ((E8_12 w).mp v15).2.2 h
  have v20 : p.H 7 8 := Classical.byContradiction (fun h => s484 w v16 h a2)
  have v21 : ¬p.D 7 11 := fun h => ((H6_11 w).mp v17).1 h
  have v22 : ¬p.D 8 8 := fun h => ((H7_8 w).mp v20).1 h
  have v23 : ¬p.H 8 8 := fun h => ((H7_8 w).mp v20).2.1 h
  have v24 : ¬p.H 7 9 := fun h => ((H7_9 w).mp h).2.2.1 v20
  have v25 : ¬p.H 7 10 := fun h => s473 w h v21 v19 v18
  have v26 : p.D 9 8 := Classical.byContradiction (fun h => v22 ((D8_8 w).mpr ⟨h, a1, v23⟩))
  have v27 : p.H 8 10 := Classical.byContradiction (fun h => s405 w v25 h v24)
  have v28 : ¬p.H 9 8 := fun h => ((D9_8 w).mp v26).2.2 h
  s474 w v28 v27

private theorem s495 (w : Blocked p) : p.H 8 10 → ¬p.E 8 13 → ¬p.T 7 8 → ¬p.E 8 11 → p.T 5 3 → False :=
  fun a0 a1 a2 a3 a4 =>
  have v0 : ¬p.T 5 5 := fun h => s456 w h
  have v1 : p.H 7 12 := Classical.byContradiction (fun h => s488 w h a4)
  have v2 : ¬p.H 7 13 := fun h => ((H7_13 w).mp h).2.2.1 v1
  have v3 : ¬p.E 7 13 := fun h => ((E7_13 w).mp h).2.2 v1
  have v4 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a4
  have v5 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v0 h v4)
  have v6 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v5).1 h
  have v7 : ¬p.H 9 10 := fun h => ((H8_10 w).mp a0).2.1 h
  have v8 : ¬p.H 8 11 := fun h => ((H8_11 w).mp h).2.2.1 a0
  have v9 : p.H 9 8 := Classical.byContradiction (fun h => s474 w h a0)
  have v10 : ¬p.H 8 13 := fun h => s475 w a0 h
  have v11 : p.E 8 12 := Classical.byContradiction (fun h => s400 w h a3 v8)
  have v12 : ¬p.H 9 9 := fun h => ((H9_9 w).mp h).2.2.1 v9
  have v13 : p.E 8 14 := Classical.byContradiction (fun h => s401 w h a1 v10)
  have v14 : ¬p.H 8 12 := fun h => ((H8_12 w).mp h).2.2.2 v11
  have v15 : p.H 10 10 := Classical.byContradiction (fun h => s391 w v7 h v12)
  have v16 : ¬p.H 8 14 := fun h => ((H8_14 w).mp h).2.2.2 v13
  have v17 : ¬p.E 8 15 := fun h => ((E8_15 w).mp h).2.1 v13
  have v18 : ¬p.T 8 6 := fun h => ((T8_6 w).mp h).2.2 v13
  have v19 : ¬p.D 11 10 := fun h => ((H10_10 w).mp v15).1 h
  have v20 : ¬p.H 11 10 := fun h => ((H10_10 w).mp v15).2.1 h
  have v21 : ¬p.E 10 11 := fun h => ((E10_11 w).mp h).2.2 v15
  have v22 : ¬p.H 10 11 := fun h => ((H10_11 w).mp h).2.2.1 v15
  have v23 : p.H 7 14 := Classical.byContradiction (fun h => s409 w h v16 v2)
  have v24 : p.T 7 6 := Classical.byContradiction (fun h => h ((T7_6 w).mpr ⟨v18, v6, v3⟩))
  have v25 : p.D 11 9 := Classical.byContradiction (fun h => s382 w v19 h v20)
  have v26 : p.E 9 11 := Classical.byContradiction (fun h => s393 w h v21 v7)
  have v27 : p.E 10 12 := Classical.byContradiction (fun h => s387 w h v21 v22)
  have v28 : ¬p.E 7 15 := fun h => ((E7_15 w).mp h).2.2 v23
  have v29 : ¬p.T 7 7 := fun h => ((T7_7 w).mp h).2.1 v24
  have v30 : ¬p.H 11 9 := fun h => ((D11_9 w).mp v25).2.2 h
  have v31 : ¬p.H 9 11 := fun h => ((H9_11 w).mp h).2.2.2 v26
  have v32 : ¬p.H 10 12 := fun h => ((H10_12 w).mp h).2.2.2 v27
  have v33 : p.T 8 8 := Classical.byContradiction (fun h => a2 ((T7_8 w).mpr ⟨h, v29, v28⟩))
  have v34 : p.H 12 10 := Classical.byContradiction (fun h => s381 w v20 h v30)
  have v35 : p.H 9 12 := Classical.byContradiction (fun h => s394 w h v32 v31)
  have v36 : ¬p.E 8 16 := fun h => ((T8_8 w).mp v33).2.2 h
  have v37 : ¬p.E 12 11 := fun h => ((E12_11 w).mp h).2.2 v34
  have v38 : ¬p.H 12 11 := fun h => ((H12_11 w).mp h).2.2.1 v34
  have v39 : ¬p.H 9 13 := fun h => ((H9_13 w).mp h).2.2.1 v35
  have v40 : p.H 8 15 := Classical.byContradiction (fun h => s402 w v36 v17 h)
  have v41 : p.E 11 11 := Classical.byContradiction (fun h => s383 w h v37 v20)
  have v42 : p.E 12 12 := Classical.byContradiction (fun h => s376 w h v37 v38)
  have v43 : p.D 9 13 := Classical.byContradiction (fun h => v10 ((H8_13 w).mpr ⟨h, v39, v14, a1⟩))
  have v44 : ¬p.D 9 15 := fun h => ((H8_15 w).mp v40).1 h
  have v45 : ¬p.H 9 15 := fun h => ((H8_15 w).mp v40).2.1 h
  have v46 : ¬p.H 11 11 := fun h => ((H11_11 w).mp h).2.2.2 v41
  have v47 : ¬p.H 12 12 := fun h => ((H12_12 w).mp h).2.2.2 v42
  have v48 : ¬p.E 12 13 := fun h => ((E12_13 w).mp h).2.1 v42
  have v49 : ¬p.D 10 13 := fun h => ((D9_13 w).mp v43).1 h
  have v50 : ¬p.D 9 14 := fun h => ((D9_14 w).mp h).2.1 v43
  have v51 : p.H 11 12 := Classical.byContradiction (fun h => s384 w h v47 v46)
  have v52 : ¬p.H 12 14 := fun h => s481 w h v48
  have v53 : p.D 10 15 := Classical.byContradiction (fun h => v44 ((D9_15 w).mpr ⟨h, v50, v45⟩))
  have v54 : ¬p.H 11 13 := fun h => ((H11_13 w).mp h).2.2.1 v51
  have v55 : p.H 11 14 := Classical.byContradiction (fun h => s385 w h v52 v54)
  have v56 : ¬p.D 10 14 := fun h => ((D10_15 w).mp v53).2.1 h
  have v57 : ¬p.D 11 14 := fun h => ((D11_14 w).mp h).2.2 v55
  have v58 : ¬p.H 10 14 := fun h => ((H10_14 w).mp h).2.1 v55
  v56 ((D10_14 w).mpr ⟨v57, v49, v58⟩)

private theorem s496 (w : Blocked p) : ¬p.H 8 11 → ¬p.H 8 10 → ¬p.D 7 11 → ¬p.E 8 11 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.H 7 10 := fun h => s473 w h a2 a0 a3
  have v1 : p.D 9 11 := Classical.byContradiction (fun h => s472 w h a1 a0 a3)
  have v2 : p.H 7 9 := Classical.byContradiction (fun h => s405 w v0 a1 h)
  have v3 : ¬p.D 9 10 := fun h => ((D9_11 w).mp v1).2.1 h
  have v4 : ¬p.H 7 8 := fun h => ((H7_9 w).mp v2).2.2.1 h
  s480 w a1 v3 v0 a3 v4

private theorem s497 (w : Blocked p) : ¬p.H 9 9 → ¬p.D 9 8 → ¬p.H 9 10 → ¬p.D 9 9 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : p.H 10 10 := Classical.byContradiction (fun h => s391 w a2 h a0)
  have v1 : p.D 10 9 := Classical.byContradiction (fun h => a3 ((D9_9 w).mpr ⟨h, a1, a0⟩))
  have v2 : ¬p.D 11 10 := fun h => ((H10_10 w).mp v0).1 h
  have v3 : ¬p.H 11 10 := fun h => ((H10_10 w).mp v0).2.1 h
  have v4 : ¬p.D 11 9 := fun h => ((D10_9 w).mp v1).1 h
  s382 w v2 v4 v3

private theorem s498 (w : Blocked p) : ¬p.H 7 10 → ¬p.H 8 10 → ¬p.E 8 11 → ¬p.H 7 7 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : p.H 7 9 := Classical.byContradiction (fun h => s405 w a0 a1 h)
  have v1 : ¬p.H 7 8 := fun h => ((H7_9 w).mp v0).2.2.1 h
  have v2 : ¬p.E 7 9 := fun h => ((H7_9 w).mp v0).2.2.2 h
  have v3 : p.D 9 10 := Classical.byContradiction (fun h => s480 w a1 h a0 a2 v1)
  have v4 : p.E 8 9 := Classical.byContradiction (fun h => s404 w v2 h v1)
  have v5 : ¬p.D 9 9 := fun h => ((D9_10 w).mp v3).2.1 h
  have v6 : ¬p.H 9 10 := fun h => ((D9_10 w).mp v3).2.2 h
  have v7 : ¬p.H 8 8 := fun h => ((E8_9 w).mp v4).2.2 h
  have v8 : p.D 8 8 := Classical.byContradiction (fun h => s403 w v1 h v7 a3)
  have v9 : ¬p.D 9 8 := fun h => ((D8_8 w).mp v8).1 h
  have v10 : p.H 9 9 := Classical.byContradiction (fun h => s497 w h v9 v6 v5)
  have v11 : ¬p.H 9 8 := fun h => ((H9_9 w).mp v10).2.2.1 h
  have v12 : p.D 9 7 := Classical.byContradiction (fun h => s389 w v9 h v11)
  have v13 : p.H 8 7 := Classical.byContradiction (fun h => s397 w v7 v9 v11 h)
  ((H8_7 w).mp v13).1 v12

private theorem s499 (w : Blocked p) : ¬p.E 9 9 → ¬p.H 9 8 → ¬p.E 6 8 → ¬p.E 6 9 → ¬p.H 7 7 → False :=
  fun a0 a1 a2 a3 a4 =>
  have v0 : p.E 10 9 := Classical.byContradiction (fun h => s390 w a0 h a1)
  have v1 : ¬p.H 10 8 := fun h => ((E10_9 w).mp v0).2.2 h
  have v2 : p.H 9 7 := Classical.byContradiction (fun h => s388 w a1 v1 h)
  have v3 : ¬p.D 9 7 := fun h => ((D9_7 w).mp h).2.2 v2
  have v4 : p.D 9 8 := Classical.byContradiction (fun h => s389 w h v3 a1)
  have v5 : ¬p.H 8 8 := fun h => ((H8_8 w).mp h).1 v4
  have v6 : ¬p.D 8 8 := fun h => ((D8_8 w).mp h).1 v4
  have v7 : p.E 8 9 := Classical.byContradiction (fun h => s398 w h a0 v5)
  have v8 : p.H 7 8 := Classical.byContradiction (fun h => s403 w h v6 v5 a4)
  have v9 : ¬p.E 7 9 := fun h => ((E7_9 w).mp h).1 v7
  have v10 : ¬p.H 6 8 := fun h => ((H6_8 w).mp h).2.1 v8
  a3 ((E6_9 w).mpr ⟨v9, a2, v10⟩)

private theorem s500 (w : Blocked p) : p.H 7 8 → ¬p.E 6 8 → ¬p.E 6 9 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.E 7 9 := fun h => ((E7_9 w).mp h).2.2 a0
  have v1 : ¬p.H 6 8 := fun h => ((H6_8 w).mp h).2.1 a0
  a2 ((E6_9 w).mpr ⟨v0, a1, v1⟩)

private theorem s501 (w : Blocked p) : p.H 8 8 → p.D 9 10 → ¬p.E 6 8 → ¬p.E 6 9 → ¬p.H 7 7 → False :=
  fun a0 a1 a2 a3 a4 =>
  have v0 : ¬p.H 9 10 := fun h => ((D9_10 w).mp a1).2.2 h
  have v1 : ¬p.D 9 9 := fun h => ((D9_10 w).mp a1).2.1 h
  have v2 : ¬p.D 9 8 := fun h => ((H8_8 w).mp a0).1 h
  have v3 : ¬p.H 9 8 := fun h => ((H8_8 w).mp a0).2.1 h
  have v4 : p.H 9 9 := Classical.byContradiction (fun h => s497 w h v2 v0 v1)
  have v5 : p.E 9 9 := Classical.byContradiction (fun h => s499 w h v3 a2 a3 a4)
  ((H9_9 w).mp v4).2.2.2 v5

private theorem s502 (w : Blocked p) : p.H 9 9 → ¬p.E 6 8 → ¬p.E 6 9 → ¬p.H 7 7 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.H 9 8 := fun h => ((H9_9 w).mp a0).2.2.1 h
  have v1 : ¬p.E 9 9 := fun h => ((H9_9 w).mp a0).2.2.2 h
  s499 w v1 v0 a1 a2 a3

private theorem s503 (w : Blocked p) : ¬p.D 9 8 → ¬p.H 9 8 → p.H 8 11 → ¬p.E 6 8 → ¬p.E 6 9 → ¬p.H 7 7 → False :=
  fun a0 a1 a2 a3 a4 a5 =>
  have v0 : ¬p.H 9 11 := fun h => ((H8_11 w).mp a2).2.1 h
  have v1 : ¬p.D 9 11 := fun h => ((H8_11 w).mp a2).1 h
  have v2 : p.D 9 7 := Classical.byContradiction (fun h => s389 w a0 h a1)
  have v3 : ¬p.H 9 7 := fun h => ((D9_7 w).mp v2).2.2 h
  have v4 : ¬p.H 8 7 := fun h => ((H8_7 w).mp h).1 v2
  have v5 : p.H 10 8 := Classical.byContradiction (fun h => s388 w a1 h v3)
  have v6 : p.H 8 8 := Classical.byContradiction (fun h => s397 w h a0 a1 v4)
  have v7 : ¬p.D 11 8 := fun h => ((H10_8 w).mp v5).1 h
  have v8 : ¬p.H 11 8 := fun h => ((H10_8 w).mp v5).2.1 h
  have v9 : ¬p.E 10 9 := fun h => ((E10_9 w).mp h).2.2 v5
  have v10 : ¬p.H 10 9 := fun h => ((H10_9 w).mp h).2.2.1 v5
  have v11 : ¬p.D 9 10 := fun h => s501 w v6 h a3 a4 a5
  have v12 : p.D 11 7 := Classical.byContradiction (fun h => s379 w v7 h v8)
  have v13 : p.E 10 10 := Classical.byContradiction (fun h => s386 w h v9 v10)
  have v14 : p.D 10 11 := Classical.byContradiction (fun h => v1 ((D9_11 w).mpr ⟨h, v11, v0⟩))
  have v15 : ¬p.H 11 7 := fun h => ((D11_7 w).mp v12).2.2 h
  have v16 : ¬p.H 10 10 := fun h => ((H10_10 w).mp h).2.2.2 v13
  have v17 : ¬p.E 10 11 := fun h => ((E10_11 w).mp h).2.1 v13
  have v18 : ¬p.D 11 11 := fun h => ((D10_11 w).mp v14).1 h
  have v19 : ¬p.H 10 11 := fun h => ((D10_11 w).mp v14).2.2 h
  have v20 : p.H 12 8 := Classical.byContradiction (fun h => s378 w v8 h v15)
  have v21 : p.H 11 11 := Classical.byContradiction (fun h => v19 ((H10_11 w).mpr ⟨v18, h, v16, v17⟩))
  have v22 : ¬p.E 12 9 := fun h => ((E12_9 w).mp h).2.2 v20
  have v23 : ¬p.H 11 10 := fun h => ((H11_11 w).mp v21).2.2.1 h
  have v24 : ¬p.E 11 11 := fun h => ((H11_11 w).mp v21).2.2.2 h
  have v25 : p.E 11 9 := Classical.byContradiction (fun h => s380 w h v22 v8)
  have v26 : p.E 12 11 := Classical.byContradiction (fun h => s383 w v24 h v23)
  have v27 : ¬p.H 11 9 := fun h => ((H11_9 w).mp h).2.2.2 v25
  have v28 : ¬p.H 12 10 := fun h => ((E12_11 w).mp v26).2.2 h
  s381 w v23 v28 v27

private theorem s504 (w : Blocked p) : p.D 9 8 → ¬p.H 7 8 → ¬p.H 7 7 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.H 8 8 := fun h => ((H8_8 w).mp h).1 a0
  have v1 : ¬p.D 8 8 := fun h => ((D8_8 w).mp h).1 a0
  s403 w a1 v1 v0 a2

private theorem s505 (w : Blocked p) : ¬p.T 7 4 → p.E 6 10 → p.D 7 7 → p.T 5 3 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.T 3 8 := fun h => s445 w h
  have v1 : ¬p.T 3 7 := fun h => s454 w h
  have v2 : ¬p.H 5 9 := fun h => s463 w h
  have v3 : ¬p.T 5 5 := fun h => s456 w h
  have v4 : ¬p.H 7 7 := fun h => ((D7_7 w).mp a2).2.2 h
  have v5 : ¬p.E 6 9 := fun h => ((E6_10 w).mp a1).2.1 h
  have v6 : ¬p.D 8 7 := fun h => ((D7_7 w).mp a2).1 h
  have v7 : p.T 8 3 := Classical.byContradiction (fun h => s494 w h v6 a3)
  have v8 : ¬p.T 7 3 := fun h => ((T7_3 w).mp h).1 v7
  have v9 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a3).1 h
  have v10 : p.T 6 2 := Classical.byContradiction (fun h => v9 ((T6_3 w).mpr ⟨v8, h, v5⟩))
  have v11 : ¬p.E 6 8 := fun h => ((T6_2 w).mp v10).2.2 h
  have v12 : ¬p.H 7 8 := fun h => s500 w h v11 v5
  have v13 : ¬p.D 9 8 := fun h => s504 w h v12 v4
  have v14 : ¬p.H 9 9 := fun h => s502 w h v11 v5 v4
  have v15 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a3
  have v16 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v3 h v15)
  have v17 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v16).2.2 h
  have v18 : ¬p.H 5 11 := fun h => s485 w h v17
  have v19 : p.H 7 12 := Classical.byContradiction (fun h => s488 w h a3)
  have v20 : ¬p.H 6 12 := fun h => ((H6_12 w).mp h).2.1 v19
  have v21 : p.H 5 12 := Classical.byContradiction (fun h => s421 w h v20 v18)
  have v22 : ¬p.E 5 13 := fun h => ((E5_13 w).mp h).2.2 v21
  have v23 : ¬p.T 6 6 := fun h => ((T6_6 w).mp h).2.1 v16
  have v24 : ¬p.H 6 10 := fun h => ((H6_10 w).mp h).2.2.2 a1
  have v25 : p.H 5 10 := Classical.byContradiction (fun h => s419 w h v24 v2)
  have v26 : ¬p.E 5 11 := fun h => ((E5_11 w).mp h).2.2 v25
  have v27 : p.T 5 6 := Classical.byContradiction (fun h => h ((T5_6 w).mpr ⟨v23, v3, v26⟩))
  have v28 : ¬p.T 5 7 := fun h => ((T5_7 w).mp h).2.1 v27
  have v29 : ¬p.H 4 10 := fun h => ((H4_10 w).mp h).2.1 v25
  have v30 : p.E 4 11 := Classical.byContradiction (fun h => s425 w h v26 v29)
  have v31 : ¬p.E 3 11 := fun h => ((E3_11 w).mp h).1 v30
  have v32 : p.T 4 8 := Classical.byContradiction (fun h => v0 ((T3_8 w).mpr ⟨h, v1, v31⟩))
  have v33 : ¬p.T 5 8 := fun h => ((T4_8 w).mp v32).1 h
  have v34 : p.T 6 8 := Classical.byContradiction (fun h => v33 ((T5_8 w).mpr ⟨h, v28, v22⟩))
  have v35 : ¬p.T 7 8 := fun h => ((T6_8 w).mp v34).1 h
  have v36 : ¬p.E 8 11 := fun h => ((T8_3 w).mp v7).2.2 h
  have v37 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v16).1 h
  have v38 : p.T 8 5 := Classical.byContradiction (fun h => s439 w v37 h a0)
  have v39 : p.E 6 13 := Classical.byContradiction (fun h => s491 w h a0 a3)
  have v40 : ¬p.E 8 13 := fun h => ((T8_5 w).mp v38).2.2 h
  have v41 : ¬p.E 6 12 := fun h => ((E6_13 w).mp v39).2.1 h
  have v42 : p.H 6 11 := Classical.byContradiction (fun h => s413 w v41 v17 h)
  have v43 : ¬p.D 7 11 := fun h => ((H6_11 w).mp v42).1 h
  have v44 : ¬p.H 8 10 := fun h => s495 w h v40 v35 v36 a3
  have v45 : p.H 8 11 := Classical.byContradiction (fun h => s496 w h v44 v43 v36)
  have v46 : p.H 9 8 := Classical.byContradiction (fun h => s503 w v13 h v45 v11 v5 v4)
  have v47 : ¬p.E 9 9 := fun h => ((E9_9 w).mp h).2.2 v46
  have v48 : ¬p.H 8 8 := fun h => ((H8_8 w).mp h).2.1 v46
  have v49 : p.E 8 9 := Classical.byContradiction (fun h => s398 w h v47 v48)
  have v50 : ¬p.H 8 9 := fun h => ((H8_9 w).mp h).2.2.2 v49
  have v51 : ¬p.E 8 10 := fun h => ((E8_10 w).mp h).2.1 v49
  have v52 : p.E 9 11 := Classical.byContradiction (fun h => v36 ((E8_11 w).mpr ⟨h, v51, v44⟩))
  have v53 : ¬p.H 9 10 := fun h => ((E9_11 w).mp v52).2.2 h
  have v54 : p.D 9 10 := Classical.byContradiction (fun h => v44 ((H8_10 w).mpr ⟨h, v53, v50, v51⟩))
  have v55 : p.D 9 9 := Classical.byContradiction (fun h => s497 w v14 v13 v53 h)
  ((D9_10 w).mp v54).2.1 v55

private theorem s506 (w : Blocked p) : p.E 8 9 → ¬p.H 8 10 → ¬p.D 9 8 → ¬p.H 9 9 → ¬p.E 8 11 → False :=
  fun a0 a1 a2 a3 a4 =>
  have v0 : ¬p.H 8 9 := fun h => ((H8_9 w).mp h).2.2.2 a0
  have v1 : ¬p.E 8 10 := fun h => ((E8_10 w).mp h).2.1 a0
  have v2 : p.E 9 11 := Classical.byContradiction (fun h => a4 ((E8_11 w).mpr ⟨h, v1, a1⟩))
  have v3 : ¬p.H 9 10 := fun h => ((E9_11 w).mp v2).2.2 h
  have v4 : p.D 9 10 := Classical.byContradiction (fun h => a1 ((H8_10 w).mpr ⟨h, v3, v0, v1⟩))
  have v5 : p.D 9 9 := Classical.byContradiction (fun h => s497 w a3 a2 v3 h)
  ((D9_10 w).mp v4).2.1 v5

private theorem s507 (w : Blocked p) : ¬p.H 8 8 → ¬p.E 8 9 → ¬p.D 9 8 → False :=
  fun a0 a1 a2 =>
  have v0 : p.E 9 9 := Classical.byContradiction (fun h => s398 w a1 h a0)
  have v1 : ¬p.H 9 8 := fun h => ((E9_9 w).mp v0).2.2 h
  have v2 : p.D 9 7 := Classical.byContradiction (fun h => s389 w a2 h v1)
  have v3 : p.H 8 7 := Classical.byContradiction (fun h => s397 w a0 a2 v1 h)
  ((H8_7 w).mp v3).1 v2

private theorem s508 (w : Blocked p) : p.E 6 10 → p.D 7 7 → p.T 5 3 → False :=
  fun a0 a1 a2 =>
  have v0 : ¬p.H 5 9 := fun h => s463 w h
  have v1 : ¬p.T 5 5 := fun h => s456 w h
  have v2 : ¬p.T 3 7 := fun h => s454 w h
  have v3 : ¬p.T 3 8 := fun h => s445 w h
  have v4 : ¬p.D 8 7 := fun h => ((D7_7 w).mp a1).1 h
  have v5 : p.T 8 3 := Classical.byContradiction (fun h => s494 w h v4 a2)
  have v6 : ¬p.T 7 3 := fun h => ((T7_3 w).mp h).1 v5
  have v7 : ¬p.E 8 11 := fun h => ((T8_3 w).mp v5).2.2 h
  have v8 : ¬p.H 7 7 := fun h => ((D7_7 w).mp a1).2.2 h
  have v9 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a2
  have v10 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v1 h v9)
  have v11 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v10).2.2 h
  have v12 : ¬p.H 5 11 := fun h => s485 w h v11
  have v13 : p.H 7 12 := Classical.byContradiction (fun h => s488 w h a2)
  have v14 : ¬p.H 6 12 := fun h => ((H6_12 w).mp h).2.1 v13
  have v15 : p.H 5 12 := Classical.byContradiction (fun h => s421 w h v14 v12)
  have v16 : ¬p.E 5 13 := fun h => ((E5_13 w).mp h).2.2 v15
  have v17 : ¬p.H 7 13 := fun h => ((H7_13 w).mp h).2.2.1 v13
  have v18 : ¬p.E 7 13 := fun h => ((E7_13 w).mp h).2.2 v13
  have v19 : ¬p.D 7 12 := fun h => ((D7_12 w).mp h).2.2 v13
  have v20 : ¬p.T 6 6 := fun h => ((T6_6 w).mp h).2.1 v10
  have v21 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v10).1 h
  have v22 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a2).1 h
  have v23 : ¬p.E 6 9 := fun h => ((E6_10 w).mp a0).2.1 h
  have v24 : ¬p.H 6 10 := fun h => ((H6_10 w).mp h).2.2.2 a0
  have v25 : p.T 6 2 := Classical.byContradiction (fun h => v22 ((T6_3 w).mpr ⟨v6, h, v23⟩))
  have v26 : p.H 5 10 := Classical.byContradiction (fun h => s419 w h v24 v0)
  have v27 : ¬p.E 6 8 := fun h => ((T6_2 w).mp v25).2.2 h
  have v28 : ¬p.E 5 11 := fun h => ((E5_11 w).mp h).2.2 v26
  have v29 : ¬p.H 4 10 := fun h => ((H4_10 w).mp h).2.1 v26
  have v30 : p.T 5 6 := Classical.byContradiction (fun h => h ((T5_6 w).mpr ⟨v20, v1, v28⟩))
  have v31 : p.E 4 11 := Classical.byContradiction (fun h => s425 w h v28 v29)
  have v32 : ¬p.T 5 7 := fun h => ((T5_7 w).mp h).2.1 v30
  have v33 : ¬p.E 3 11 := fun h => ((E3_11 w).mp h).1 v31
  have v34 : p.T 4 8 := Classical.byContradiction (fun h => v3 ((T3_8 w).mpr ⟨h, v2, v33⟩))
  have v35 : ¬p.T 5 8 := fun h => ((T4_8 w).mp v34).1 h
  have v36 : p.T 6 8 := Classical.byContradiction (fun h => v35 ((T5_8 w).mpr ⟨h, v32, v16⟩))
  have v37 : ¬p.T 6 7 := fun h => ((T6_8 w).mp v36).2.1 h
  have v38 : ¬p.E 6 14 := fun h => ((T6_8 w).mp v36).2.2 h
  have v39 : ¬p.H 7 8 := fun h => s500 w h v27 v23
  have v40 : ¬p.H 9 9 := fun h => s502 w h v27 v23 v8
  have v41 : ¬p.D 9 8 := fun h => s504 w h v39 v8
  have v42 : p.T 7 4 := Classical.byContradiction (fun h => s505 w h a0 a1 a2)
  have v43 : ¬p.E 7 11 := fun h => ((T7_4 w).mp v42).2.2 h
  have v44 : p.H 7 10 := Classical.byContradiction (fun h => s407 w v43 v7 h)
  have v45 : ¬p.H 8 10 := fun h => ((H7_10 w).mp v44).2.1 h
  have v46 : ¬p.E 8 9 := fun h => s506 w h v45 v41 v40 v7
  have v47 : p.H 8 8 := Classical.byContradiction (fun h => s507 w h v46 v41)
  have v48 : ¬p.H 9 8 := fun h => ((H8_8 w).mp v47).2.1 h
  have v49 : ¬p.H 8 11 := fun h => s503 w v41 v48 h v27 v23 v8
  have v50 : p.E 8 12 := Classical.byContradiction (fun h => s400 w h v7 v49)
  have v51 : p.D 7 11 := Classical.byContradiction (fun h => s473 w v44 h v49 v7)
  have v52 : ¬p.E 8 13 := fun h => ((E8_13 w).mp h).2.1 v50
  have v53 : ¬p.H 6 11 := fun h => ((H6_11 w).mp h).1 v51
  have v54 : p.E 6 12 := Classical.byContradiction (fun h => s413 w h v11 v53)
  have v55 : ¬p.E 6 13 := fun h => ((E6_13 w).mp h).2.1 v54
  have v56 : p.H 6 13 := Classical.byContradiction (fun h => s414 w v38 v55 h)
  have v57 : p.T 7 7 := Classical.byContradiction (fun h => v37 ((T6_7 w).mpr ⟨h, v20, v55⟩))
  have v58 : ¬p.D 7 13 := fun h => ((H6_13 w).mp v56).1 h
  have v59 : ¬p.T 7 6 := fun h => ((T7_7 w).mp v57).2.1 h
  have v60 : p.D 8 13 := Classical.byContradiction (fun h => v58 ((D7_13 w).mpr ⟨h, v19, v17⟩))
  have v61 : p.T 8 6 := Classical.byContradiction (fun h => v59 ((T7_6 w).mpr ⟨h, v21, v18⟩))
  have v62 : ¬p.H 8 13 := fun h => ((D8_13 w).mp v60).2.2 h
  have v63 : ¬p.E 8 14 := fun h => ((T8_6 w).mp v61).2.2 h
  s401 w v63 v52 v62

private theorem s509 (w : Blocked p) : ¬p.E 6 10 → p.T 5 3 → False :=
  fun a0 a1 =>
  have v0 : ¬p.T 5 5 := fun h => s456 w h
  have v1 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 a1
  have v2 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v0 h v1)
  have v3 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v2).2.2 h
  have v4 : ¬p.T 6 4 := fun h => ((T6_5 w).mp v2).2.1 h
  have v5 : ¬p.T 6 3 := fun h => ((T5_3 w).mp a1).1 h
  have v6 : p.T 7 4 := Classical.byContradiction (fun h => v4 ((T6_4 w).mpr ⟨h, v5, a0⟩))
  have v7 : p.E 7 11 := Classical.byContradiction (fun h => s489 w a0 h v3)
  ((T7_4 w).mp v6).2.2 v7

private theorem s510 (w : Blocked p) : p.H 7 10 → p.H 3 6 → False :=
  fun a0 a1 =>
  have v0 : ¬p.T 3 8 := fun h => s445 w h
  have v1 : ¬p.T 3 7 := fun h => s454 w h
  have v2 : ¬p.H 5 9 := fun h => s463 w h
  have v3 : ¬p.T 3 4 := fun h => s442 w h
  have v4 : ¬p.T 4 4 := fun h => s457 w h
  have v5 : ¬p.T 5 5 := fun h => s456 w h
  have v6 : ¬p.E 3 7 := fun h => ((E3_7 w).mp h).2.2 a1
  have v7 : p.T 3 3 := Classical.byContradiction (fun h => v3 ((T3_4 w).mpr ⟨v4, h, v6⟩))
  have v8 : ¬p.T 4 3 := fun h => ((T3_3 w).mp v7).1 h
  have v9 : p.E 4 8 := Classical.byContradiction (fun h => s468 w h v8)
  have v10 : ¬p.E 4 7 := fun h => ((E4_8 w).mp v9).2.1 h
  have v11 : ¬p.H 4 6 := fun h => ((H3_6 w).mp a1).2.1 h
  have v12 : p.E 4 6 := Classical.byContradiction (fun h => s467 w v9 h v11)
  have v13 : ¬p.T 4 2 := fun h => ((T4_2 w).mp h).2.2 v12
  have v14 : p.T 5 3 := Classical.byContradiction (fun h => v8 ((T4_3 w).mpr ⟨h, v13, v10⟩))
  have v15 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 v14
  have v16 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v5 h v15)
  have v17 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v16).2.2 h
  have v18 : ¬p.H 5 11 := fun h => s485 w h v17
  have v19 : p.H 7 12 := Classical.byContradiction (fun h => s488 w h v14)
  have v20 : ¬p.H 6 12 := fun h => ((H6_12 w).mp h).2.1 v19
  have v21 : p.H 5 12 := Classical.byContradiction (fun h => s421 w h v20 v18)
  have v22 : ¬p.E 5 13 := fun h => ((E5_13 w).mp h).2.2 v21
  have v23 : ¬p.T 6 6 := fun h => ((T6_6 w).mp h).2.1 v16
  have v24 : p.E 6 10 := Classical.byContradiction (fun h => s509 w h v14)
  have v25 : ¬p.H 6 10 := fun h => ((H6_10 w).mp h).2.2.2 v24
  have v26 : p.H 5 10 := Classical.byContradiction (fun h => s419 w h v25 v2)
  have v27 : ¬p.E 5 11 := fun h => ((E5_11 w).mp h).2.2 v26
  have v28 : p.T 5 6 := Classical.byContradiction (fun h => h ((T5_6 w).mpr ⟨v23, v5, v27⟩))
  have v29 : ¬p.T 5 7 := fun h => ((T5_7 w).mp h).2.1 v28
  have v30 : ¬p.H 4 10 := fun h => ((H4_10 w).mp h).2.1 v26
  have v31 : p.E 4 11 := Classical.byContradiction (fun h => s425 w h v27 v30)
  have v32 : ¬p.E 3 11 := fun h => ((E3_11 w).mp h).1 v31
  have v33 : p.T 4 8 := Classical.byContradiction (fun h => v0 ((T3_8 w).mpr ⟨h, v1, v32⟩))
  have v34 : ¬p.T 5 8 := fun h => ((T4_8 w).mp v33).1 h
  have v35 : p.T 6 8 := Classical.byContradiction (fun h => v34 ((T5_8 w).mpr ⟨h, v29, v22⟩))
  have v36 : ¬p.E 6 14 := fun h => ((T6_8 w).mp v35).2.2 h
  have v37 : ¬p.T 6 7 := fun h => ((T6_8 w).mp v35).2.1 h
  have v38 : ¬p.T 6 3 := fun h => ((T5_3 w).mp v14).1 h
  have v39 : ¬p.E 6 9 := fun h => ((E6_10 w).mp v24).2.1 h
  have v40 : ¬p.D 6 7 := fun h => s493 w h a1
  have v41 : ¬p.D 7 7 := fun h => s508 w v24 h v14
  have v42 : p.H 6 7 := Classical.byContradiction (fun h => s410 w v40 v41 h)
  have v43 : ¬p.E 6 8 := fun h => ((E6_8 w).mp h).2.2 v42
  have v44 : ¬p.H 7 8 := fun h => s500 w h v43 v39
  have v45 : ¬p.T 7 3 := fun h => s484 w h v44 v14
  have v46 : p.T 8 3 := Classical.byContradiction (fun h => s492 w v45 v39 h v38)
  have v47 : ¬p.E 8 11 := fun h => ((T8_3 w).mp v46).2.2 h
  have v48 : ¬p.H 7 7 := fun h => ((H6_7 w).mp v42).2.1 h
  have v49 : ¬p.D 9 8 := fun h => s504 w h v44 v48
  have v50 : ¬p.H 9 9 := fun h => s502 w h v43 v39 v48
  have v51 : ¬p.H 7 13 := fun h => ((H7_13 w).mp h).2.2.1 v19
  have v52 : ¬p.E 7 13 := fun h => ((E7_13 w).mp h).2.2 v19
  have v53 : ¬p.D 7 12 := fun h => ((D7_12 w).mp h).2.2 v19
  have v54 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v16).1 h
  have v55 : ¬p.H 8 10 := fun h => ((H7_10 w).mp a0).2.1 h
  have v56 : ¬p.E 8 9 := fun h => s506 w h v55 v49 v50 v47
  have v57 : p.H 8 8 := Classical.byContradiction (fun h => s507 w h v56 v49)
  have v58 : ¬p.H 9 8 := fun h => ((H8_8 w).mp v57).2.1 h
  have v59 : ¬p.H 8 11 := fun h => s503 w v49 v58 h v43 v39 v48
  have v60 : p.E 8 12 := Classical.byContradiction (fun h => s400 w h v47 v59)
  have v61 : p.D 7 11 := Classical.byContradiction (fun h => s473 w a0 h v59 v47)
  have v62 : ¬p.E 8 13 := fun h => ((E8_13 w).mp h).2.1 v60
  have v63 : ¬p.H 6 11 := fun h => ((H6_11 w).mp h).1 v61
  have v64 : p.E 6 12 := Classical.byContradiction (fun h => s413 w h v17 v63)
  have v65 : ¬p.E 6 13 := fun h => ((E6_13 w).mp h).2.1 v64
  have v66 : p.H 6 13 := Classical.byContradiction (fun h => s414 w v36 v65 h)
  have v67 : p.T 7 7 := Classical.byContradiction (fun h => v37 ((T6_7 w).mpr ⟨h, v23, v65⟩))
  have v68 : ¬p.D 7 13 := fun h => ((H6_13 w).mp v66).1 h
  have v69 : ¬p.T 7 6 := fun h => ((T7_7 w).mp v67).2.1 h
  have v70 : p.D 8 13 := Classical.byContradiction (fun h => v68 ((D7_13 w).mpr ⟨h, v53, v51⟩))
  have v71 : p.T 8 6 := Classical.byContradiction (fun h => v69 ((T7_6 w).mpr ⟨h, v54, v52⟩))
  have v72 : ¬p.H 8 13 := fun h => ((D8_13 w).mp v70).2.2 h
  have v73 : ¬p.E 8 14 := fun h => ((T8_6 w).mp v71).2.2 h
  s401 w v73 v62 v72

private theorem s511 (w : Blocked p) : p.H 3 6 → False :=
  fun a0 =>
  have v0 : ¬p.T 4 4 := fun h => s457 w h
  have v1 : ¬p.T 3 4 := fun h => s442 w h
  have v2 : ¬p.H 5 9 := fun h => s463 w h
  have v3 : ¬p.T 5 5 := fun h => s456 w h
  have v4 : ¬p.T 3 7 := fun h => s454 w h
  have v5 : ¬p.T 3 8 := fun h => s445 w h
  have v6 : ¬p.H 4 6 := fun h => ((H3_6 w).mp a0).2.1 h
  have v7 : ¬p.E 3 7 := fun h => ((E3_7 w).mp h).2.2 a0
  have v8 : p.T 3 3 := Classical.byContradiction (fun h => v1 ((T3_4 w).mpr ⟨v0, h, v7⟩))
  have v9 : ¬p.T 4 3 := fun h => ((T3_3 w).mp v8).1 h
  have v10 : p.E 4 8 := Classical.byContradiction (fun h => s468 w h v9)
  have v11 : ¬p.E 4 7 := fun h => ((E4_8 w).mp v10).2.1 h
  have v12 : p.E 4 6 := Classical.byContradiction (fun h => s467 w v10 h v6)
  have v13 : ¬p.T 4 2 := fun h => ((T4_2 w).mp h).2.2 v12
  have v14 : p.T 5 3 := Classical.byContradiction (fun h => v9 ((T4_3 w).mpr ⟨h, v13, v11⟩))
  have v15 : ¬p.T 6 3 := fun h => ((T5_3 w).mp v14).1 h
  have v16 : ¬p.T 5 4 := fun h => ((T5_4 w).mp h).2.1 v14
  have v17 : p.T 6 5 := Classical.byContradiction (fun h => s440 w v3 h v16)
  have v18 : ¬p.T 7 5 := fun h => ((T6_5 w).mp v17).1 h
  have v19 : ¬p.E 6 11 := fun h => ((T6_5 w).mp v17).2.2 h
  have v20 : ¬p.T 6 6 := fun h => ((T6_6 w).mp h).2.1 v17
  have v21 : ¬p.H 5 11 := fun h => s485 w h v19
  have v22 : p.H 7 12 := Classical.byContradiction (fun h => s488 w h v14)
  have v23 : ¬p.H 6 12 := fun h => ((H6_12 w).mp h).2.1 v22
  have v24 : p.H 5 12 := Classical.byContradiction (fun h => s421 w h v23 v21)
  have v25 : ¬p.E 5 13 := fun h => ((E5_13 w).mp h).2.2 v24
  have v26 : ¬p.D 6 7 := fun h => s493 w h a0
  have v27 : p.E 6 10 := Classical.byContradiction (fun h => s509 w h v14)
  have v28 : ¬p.E 6 9 := fun h => ((E6_10 w).mp v27).2.1 h
  have v29 : ¬p.H 6 10 := fun h => ((H6_10 w).mp h).2.2.2 v27
  have v30 : ¬p.D 7 7 := fun h => s508 w v27 h v14
  have v31 : p.H 5 10 := Classical.byContradiction (fun h => s419 w h v29 v2)
  have v32 : p.H 6 7 := Classical.byContradiction (fun h => s410 w v26 v30 h)
  have v33 : ¬p.E 5 11 := fun h => ((E5_11 w).mp h).2.2 v31
  have v34 : ¬p.H 4 10 := fun h => ((H4_10 w).mp h).2.1 v31
  have v35 : ¬p.H 7 7 := fun h => ((H6_7 w).mp v32).2.1 h
  have v36 : ¬p.E 6 8 := fun h => ((E6_8 w).mp h).2.2 v32
  have v37 : p.T 5 6 := Classical.byContradiction (fun h => h ((T5_6 w).mpr ⟨v20, v3, v33⟩))
  have v38 : p.E 4 11 := Classical.byContradiction (fun h => s425 w h v33 v34)
  have v39 : ¬p.H 7 8 := fun h => s500 w h v36 v28
  have v40 : ¬p.T 5 7 := fun h => ((T5_7 w).mp h).2.1 v37
  have v41 : ¬p.E 3 11 := fun h => ((E3_11 w).mp h).1 v38
  have v42 : ¬p.T 7 3 := fun h => s484 w h v39 v14
  have v43 : p.T 4 8 := Classical.byContradiction (fun h => v5 ((T3_8 w).mpr ⟨h, v4, v41⟩))
  have v44 : p.T 8 3 := Classical.byContradiction (fun h => s492 w v42 v28 h v15)
  have v45 : ¬p.T 5 8 := fun h => ((T4_8 w).mp v43).1 h
  have v46 : ¬p.E 8 11 := fun h => ((T8_3 w).mp v44).2.2 h
  have v47 : p.T 6 8 := Classical.byContradiction (fun h => v45 ((T5_8 w).mpr ⟨h, v40, v25⟩))
  have v48 : ¬p.T 7 8 := fun h => ((T6_8 w).mp v47).1 h
  have v49 : ¬p.H 7 10 := fun h => s510 w h a0
  have v50 : p.E 7 11 := Classical.byContradiction (fun h => s407 w h v46 v49)
  have v51 : p.H 8 10 := Classical.byContradiction (fun h => s498 w v49 h v46 v35)
  have v52 : ¬p.T 7 4 := fun h => ((T7_4 w).mp h).2.2 v50
  have v53 : p.E 8 13 := Classical.byContradiction (fun h => s495 w v51 h v48 v46 v14)
  have v54 : p.T 8 5 := Classical.byContradiction (fun h => s439 w v18 h v52)
  ((T8_5 w).mp v54).2.2 v53

private theorem s514 (w : Blocked p) : ¬p.D 4 2 → ¬p.H 4 2 → ¬p.H 3 2 → ¬p.H 4 3 → ¬p.D 4 3 → False :=
  fun a0 a1 a2 a3 a4 =>
  have v0 : p.D 5 3 := Classical.byContradiction (fun h => a4 ((D4_3 w).mpr ⟨h, a0, a3⟩))
  have v1 : p.D 5 2 := Classical.byContradiction (fun h => s469 w a1 h a0 a2)
  ((D5_3 w).mp v0).2.1 v1

private theorem s515 (w : Blocked p) : p.H 2 5 → ¬p.E 3 5 → ¬p.D 4 5 → ¬p.H 4 5 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.D 3 5 := fun h => ((H2_5 w).mp a0).1 h
  have v1 : ¬p.H 3 5 := fun h => ((H2_5 w).mp a0).2.1 h
  have v2 : p.D 3 4 := Classical.byContradiction (fun h => v0 ((D3_5 w).mpr ⟨a2, h, v1⟩))
  have v3 : p.H 3 4 := Classical.byContradiction (fun h => v1 ((H3_5 w).mpr ⟨a2, a3, h, a1⟩))
  ((D3_4 w).mp v2).2.2 v3

private theorem s516 (w : Blocked p) : p.H 2 6 → False :=
  fun a0 =>
  have v0 : ¬p.E 2 8 := fun h => s450 w h
  have v1 : ¬p.E 2 7 := fun h => ((E2_7 w).mp h).2.2 a0
  have v2 : ¬p.H 2 7 := fun h => ((H2_7 w).mp h).2.2.1 a0
  s436 w v0 v1 v2

private theorem s517 (w : Blocked p) : ¬p.H 3 5 → ¬p.E 3 5 → ¬p.D 4 5 → ¬p.H 4 5 → False :=
  fun a0 a1 a2 a3 =>
  have v0 : ¬p.H 2 6 := fun h => s516 w h
  have v1 : ¬p.H 3 6 := fun h => s511 w h
  have v2 : ¬p.E 2 6 := fun h => s443 w h
  have v3 : ¬p.H 2 5 := fun h => s515 w h a1 a2 a3
  have v4 : p.D 3 6 := Classical.byContradiction (fun h => v0 ((H2_6 w).mpr ⟨h, v1, v3, v2⟩))
  have v5 : ¬p.D 3 5 := fun h => ((D3_6 w).mp v4).2.1 h
  have v6 : p.H 3 4 := Classical.byContradiction (fun h => a0 ((H3_5 w).mpr ⟨a2, a3, h, a1⟩))
  have v7 : p.D 3 4 := Classical.byContradiction (fun h => v5 ((D3_5 w).mpr ⟨a2, h, a0⟩))
  ((D3_4 w).mp v7).2.2 v6

private theorem s518 (w : Blocked p) : ¬p.E 4 6 → p.E 4 8 → False :=
  fun a0 a1 =>
  have v0 : ¬p.E 2 6 := fun h => s443 w h
  have v1 : p.H 4 6 := Classical.byContradiction (fun h => s467 w a1 a0 h)
  have v2 : ¬p.D 5 6 := fun h => ((H4_6 w).mp v1).1 h
  have v3 : ¬p.H 5 6 := fun h => ((H4_6 w).mp v1).2.1 h
  have v4 : ¬p.H 4 5 := fun h => ((H4_6 w).mp v1).2.2.1 h
  have v5 : p.D 5 5 := Classical.byContradiction (fun h => s416 w v2 h v3)
  have v6 : p.E 4 5 := Classical.byContradiction (fun h => s423 w a0 h v4)
  have v7 : ¬p.D 4 5 := fun h => ((D4_5 w).mp h).1 v5
  have v8 : ¬p.E 4 4 := fun h => ((E4_5 w).mp v6).2.1 h
  have v9 : ¬p.H 4 4 := fun h => ((E4_5 w).mp v6).2.2 h
  have v10 : ¬p.E 3 5 := fun h => ((E3_5 w).mp h).1 v6
  have v11 : ¬p.H 2 5 := fun h => s515 w h v10 v7 v4
  have v12 : p.E 2 5 := Classical.byContradiction (fun h => s435 w v0 h v11)
  have v13 : ¬p.E 2 4 := fun h => ((E2_5 w).mp v12).2.1 h
  have v14 : p.H 3 5 := Classical.byContradiction (fun h => s517 w h v10 v7 v4)
  have v15 : ¬p.H 3 4 := fun h => ((H3_5 w).mp v14).2.2.1 h
  have v16 : p.H 3 3 := Classical.byContradiction (fun h => s427 w v15 v9 h)
  have v17 : ¬p.D 4 3 := fun h => ((H3_3 w).mp v16).1 h
  have v18 : ¬p.H 4 3 := fun h => ((H3_3 w).mp v16).2.1 h
  have v19 : ¬p.H 3 2 := fun h => ((H3_3 w).mp v16).2.2.1 h
  have v20 : ¬p.H 2 3 := fun h => ((H2_3 w).mp h).2.1 v16
  have v21 : p.E 4 3 := Classical.byContradiction (fun h => s422 w v8 h v18)
  have v22 : p.E 2 3 := Classical.byContradiction (fun h => s434 w v13 h v20)
  have v23 : ¬p.H 4 2 := fun h => ((E4_3 w).mp v21).2.2 h
  have v24 : ¬p.H 2 2 := fun h => ((E2_3 w).mp v22).2.2 h
  have v25 : p.D 4 2 := Classical.byContradiction (fun h => s514 w h v23 v19 v18 v17)
  have v26 : p.D 3 2 := Classical.byContradiction (fun h => v24 (w.cornerH h v19))
  ((D3_2 w).mp v26).1 v25

private theorem s520 (w : Blocked p) : p.H 3 5 → False :=
  fun a0 =>
  have v0 : ¬p.E 2 6 := fun h => s443 w h
  have v1 : ¬p.H 3 4 := fun h => ((H3_5 w).mp a0).2.2.1 h
  have v2 : ¬p.H 2 5 := fun h => ((H2_5 w).mp h).2.1 a0
  have v3 : p.E 4 5 := Classical.byContradiction (fun h => s462 w a0 h)
  have v4 : p.E 2 5 := Classical.byContradiction (fun h => s435 w v0 h v2)
  have v5 : ¬p.E 4 4 := fun h => ((E4_5 w).mp v3).2.1 h
  have v6 : ¬p.H 4 4 := fun h => ((E4_5 w).mp v3).2.2 h
  have v7 : ¬p.E 2 4 := fun h => ((E2_5 w).mp v4).2.1 h
  have v8 : p.H 3 3 := Classical.byContradiction (fun h => s427 w v1 v6 h)
  have v9 : ¬p.D 4 3 := fun h => ((H3_3 w).mp v8).1 h
  have v10 : ¬p.H 4 3 := fun h => ((H3_3 w).mp v8).2.1 h
  have v11 : ¬p.H 3 2 := fun h => ((H3_3 w).mp v8).2.2.1 h
  have v12 : ¬p.H 2 3 := fun h => ((H2_3 w).mp h).2.1 v8
  have v13 : p.E 4 3 := Classical.byContradiction (fun h => s422 w v5 h v10)
  have v14 : p.E 2 3 := Classical.byContradiction (fun h => s434 w v7 h v12)
  have v15 : ¬p.H 4 2 := fun h => ((E4_3 w).mp v13).2.2 h
  have v16 : ¬p.H 2 2 := fun h => ((E2_3 w).mp v14).2.2 h
  have v17 : p.D 4 2 := Classical.byContradiction (fun h => s514 w h v15 v11 v10 v9)
  have v18 : p.D 3 2 := Classical.byContradiction (fun h => v16 (w.cornerH h v11))
  ((D3_2 w).mp v18).1 v17

private theorem s521 (w : Blocked p) : ¬p.H 4 6 → False :=
  fun a0 =>
  have v0 : ¬p.H 3 5 := fun h => s520 w h
  have v1 : ¬p.H 3 6 := fun h => s511 w h
  s429 w v1 a0 v0

private theorem s525 (w : Blocked p) : p.E 4 6 → False :=
  fun a0 =>
  have v0 : p.H 4 6 := Classical.byContradiction (fun h => s521 w h)
  ((H4_6 w).mp v0).2.2.2 a0

private theorem s526 (w : Blocked p) : p.H 4 7 → False :=
  fun a0 =>
  have v0 : p.H 4 6 := Classical.byContradiction (fun h => s521 w h)
  ((H4_7 w).mp a0).2.2.1 v0

private theorem s529 (w : Blocked p) : p.E 4 8 → False :=
  fun a0 =>
  have v0 : ¬p.E 4 6 := fun h => s525 w h
  s518 w v0 a0

private theorem s530 (w : Blocked p) : ¬p.E 4 7 → False :=
  fun a0 =>
  have v0 : ¬p.E 4 8 := fun h => s529 w h
  have v1 : ¬p.H 4 7 := fun h => s526 w h
  s424 w v0 a0 v1

private theorem s531 (w : Blocked p) : False :=
  have v0 : p.E 4 7 := Classical.byContradiction (fun h => s530 w h)
  have v1 : p.H 4 6 := Classical.byContradiction (fun h => s521 w h)
  ((E4_7 w).mp v0).2.2 v1

/-- The first and third sites force the middle one on this stencil. -/
theorem fill (h : Laws p) (x : p.T 2 4) (y : p.T 2 8) : p.T 2 6 :=
  Classical.byContradiction fun gap => s531 ⟨h, x, gap, y⟩

#print axioms fill
end BCert.Row12.LeftCertificate
