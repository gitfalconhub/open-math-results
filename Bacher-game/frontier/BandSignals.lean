import Precursor
import Windows

/-!
Sufficient vertical conditions for the next row to be forced, or to
toggle freely. The tests use only the preceding physical row. Indices
of edges always refer to the left site.
-/
namespace BCert.Second
open BCert.Window
open Classical
noncomputable section

def atX (i t r : Nat) := i*t + 2*r
def band (p : Field) (i t : Nat) : Word := fun r => p.E i (atX i t r)

def Pulse (p : Field) (i t r : Nat) : Prop :=
  let x := atX i t r
  p.E (i-1) x ∨ (t%2=1 ∧ ¬Z p (i-1) (x-1) ∧ Z p (i-1) (x-2))

def Shield (p : Field) (i t r : Nat) : Prop :=
  let x := atX i t r
  p.E (i-1) (x-1) ∧ (t%2=1 → Z p (i-1) (x-1))

def Clear (p : Field) (i t r : Nat) : Prop :=
  let x := atX i t r
  ¬p.E (i-1) x ∧ (t%2=1 → Z p (i-1) (x-1))

def riseCost (p : Field) (i t r : Nat) : Nat :=
  if Rise p (i-1) (atX i t (r+1)) then 1 else 0

def dropCost (p : Field) (i t r : Nat) : Nat :=
  if t%2=1 ∧ Drop p (i-1) (atX i t (r+1)-1) then 1 else 0

def price (p : Field) (i t r : Nat) : Nat :=
  riseCost p i t r + dropCost p i t r

def hole (p : Field) (i t r : Nat) : Nat :=
  if Shield p i t r then 0 else 1

variable {p : Field} {i r a t : Nat}

theorem left_eq (i t r : Nat) : atX i t (r+1)-2=atX i t r := by
  unfold atX
  omega

theorem high (ht : 2 ≤ t) (hr : 1 ≤ r) : 2*i+2 ≤ atX i t r := by
  have g := Nat.mul_le_mul_left i ht
  unfold atX
  omega

theorem gate_eq (hr : 1 ≤ r) (hi : 2*r<i) (t : Nat) :
    (atX i t r-1)/i=t := by
  unfold atX
  rw [show i*t+2*r-1=i*t+(2*r-1) by omega, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega), Nat.add_zero]

theorem time_eq (ht : 1 ≤ t) (i r : Nat) : atX i t r-i = atX i (t-1) r := by
  have g := Nat.mul_le_mul_left i ht
  unfold atX
  rw [Nat.mul_sub,Nat.mul_one]
  omega

theorem apart (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (x : band p i t r) : ¬band p i (t+1) r := by
  intro y
  have big := high (i:=i) (by omega : 2 ≤ t+1) hr
  have b := ((l.e (by omega) (by omega)).mp y).2.2.1
  rw [time_eq (by omega),Nat.add_sub_cancel] at b
  exact b x

theorem pulseOff (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r) (endpt : 2*r<i)
    (ht : 2 ≤ t) (force : Pulse p i t r) : ¬band p i t r := by
  intro y
  have big := high (i:=i) ht hr
  obtain ⟨up,left,_,ban⟩ := (l.e (by omega) (by omega)).mp y
  obtain ⟨odd,absent,prev⟩ := force.resolve_left up
  have n : ¬p.H i (atX i t r-2) := by
    intro u
    have b := (l.h (by omega) (by omega)).mp u
    exact prev.elim b.2.1 b.2.2.1
  exact ban ((l.h (by omega) (by omega)).mpr
    ⟨by rw [gate_eq hr endpt];exact odd,fun h => absent (.inl h),
      fun h => absent (.inr h),n,left⟩)

theorem freeGuard (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r)
    (ht : 2 ≤ t) (safe : Shield p i t r) : Clear p i t r := by
  have big := high (i:=i) ht hr
  exact ⟨fun h => ((l.e (by omega) (by omega)).mp h).2.1 safe.1,safe.2⟩

/-- A site can continue to toggle using a left neighbor in place of
    the preceding row at an odd column. -/
theorem pass (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r) (endpt : 2*r<i)
    (ht : 2 ≤ t) (permit : Clear p i t r)
    (gate : p.E (i-1) (atX i t r-1) ∨ p.E i (atX i t r-2))
    (old : ¬band p i (t-1) r) : band p i t r := by
  have big := high (i:=i) ht hr
  apply (l.e (by omega) (by omega)).mpr
  refine ⟨permit.1,?_,?_,?_⟩
  · intro y
    have b := (l.e (by omega) (by omega)).mp y
    exact gate.elim b.1 b.2.1
  · rw [time_eq (by omega)]
    exact old
  · intro h
    have b := (l.h (by omega) (by omega)).mp h
    have eq := b.1
    rw [gate_eq hr endpt] at eq
    exact (permit.2 eq).elim b.2.1 b.2.2.1

theorem freeStep (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r)
    (endpt : 2*r<i) (ht : 2 ≤ t) (safe : Shield p i t r)
    (old : ¬band p i (t-1) r) : band p i t r :=
  pass l hi hr endpt ht (freeGuard l hi hr ht safe) (.inl safe.1) old

theorem viaEdge (l : Laws p) (d : DLaw p) (hi : 6 ≤ i) (hr : 1 ≤ r)
    (endpt : 2*(r+1)<i) (ht : 2 ≤ t)
    (left : band p i t r) (old : ¬band p i (t-1) (r+1)) (off : ¬band p i t (r+1)) :
    1 ≤ price p i t r ∨ 1 ≤ dropCost p i t (r-1) := by
  have big := high (i:=i) ht hr
  have eq : atX i t (r+1) = atX i t r+2 := by unfold atX;omega
  have atRight := gate_eq (by omega) endpt t
  have atLeft : (atX i t (r+1)-3)/i=t := by
    rw [show atX i t (r+1)-3=atX i t r-1 by omega,gate_eq hr (by omega)]
  have h := precursor l d hi (by omega : 2*i+4≤atX i t (r+1))
    (by rw [left_eq];exact left) (by rw [time_eq (by omega)];exact old) off
    (by rw [atRight,atLeft];exact id)
  rw [atRight] at h
  rcases h with yes|⟨odd,yes|yes⟩
  · left
    unfold price riseCost
    rw [if_pos yes]
    omega
  · left
    unfold price dropCost
    rw [if_pos ⟨odd,yes⟩]
    omega
  right
  unfold dropCost
  rw [Nat.sub_add_cancel hr,show atX i t r-1=atX i t (r+1)-3 by omega,if_pos ⟨odd,yes⟩]
  exact Nat.le_refl _

#print axioms apart
#print axioms pulseOff
#print axioms freeStep
#print axioms pass
#print axioms viaEdge
end
end BCert.Second
