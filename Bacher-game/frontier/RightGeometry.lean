import RightTime
import DropNet
import ClockGame

/-! The price on the ordinary strip uses the odd projection of the
preceding row, and an exceptional three-site configuration. The
second alternative is impossible on closed northern strips. -/
namespace BCert.RightFlow
open Window Window.Directed Row12 Row12.Warm Row12.Crossing
open Second Second.Gap
variable {p : Field} {i x : Nat}

def exceptionAt (p : Field) (i x : Nat) :=
  odd p i x ∧ Z p (i-1) x ∧ odd p i (x+2) ∧
    (north p i x ∨ north p i (x-2))

def pulse (p : Field) (i x : Nat) :=
  (¬odd p i x ∧ odd p i (x+2)) ∨ exceptionAt p i x

theorem ordinary (l : Laws p) (d : DLaw p) (hi : 4 ≤ i)
    (b : Band i x) (b' : Band i (x+2)) (on : out p i x)
    (off : ¬ out p i (x+2))
    (noAux : ¬ (¬ north p i x ∧ north p i (x+2)))
    (noPay : ¬ pulse p i x) : ¬ old p i (x+2) ∧ odd p i x := by
  have h := Second.Falling.force l d hi b b' on off
    (fun r => r.elim noAux (fun f => noPay (.inl f)))
  exact ⟨h.2.2,h.2.1⟩

theorem birth (l : Laws p) (d : DLaw p) (hi : 4 ≤ i)
    (b : Band i x) (b' : Band i (x+2)) (s : seam p i x)
    (off : ¬ out p i x) (on : out p i (x+2)) (low : ¬ old p i (x+2))
    (safe : odd p i (x+2)) : pulse p i x := by
  by_cases z : odd p i x
  · have q : Z p (i-1) (x+1) := safe
    have central : Z p (i-1) x := Classical.byContradiction
      fun no => low (Gap.exit l b b' off on z no q)
    refine .inr ⟨z,central,safe,?_⟩
    by_contra h
    exact low (oddExit l d b b' hi s off on
      (fun t => h (.inl t)) (fun t => h (.inr t)) z q)
  exact .inl ⟨z,safe⟩

theorem no_triple (d : DLaw p) (hm : 3 ≤ i) (hx : 3*i < x)
    (h : ¬ p.H (i-1) (x-1)) (h' : ¬ p.H (i-1) x) :
    ¬ exceptionAt p i x :=
  fun r => pair d (by omega) (by omega) r.1 r.2.1 h h'

def word (L : Set Pos) (k a : Nat) : Rows :=
  fun j e => Travel.sample L k j (a+e)

def prior (L : Set Pos) (k a : Nat) : Rows :=
  fun j e => E L (2*k-1) (Travel.slot k j (a+e))

def test (L : Set Pos) (k a : Nat) : Test :=
  fun t => ⟨fun e => odd (field L) (2*k) (mid k t (a+e)),
    fun e => pulse (field L) (2*k) (mid k t (a+e))⟩

variable {L : Set Pos} {k a n t T e : Nat}

theorem prior_eq (L : Set Pos) (k a t e : Nat) :
    prior L k a (t+1) e = north (field L) (2*k) (mid k t (a+e)) := by
  change E L (2*k-1) (Travel.slot _ _ _) = E L (2*k-1) (mid k t (a+e)+2*k)
  rw [slot_mid]

theorem excluded (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) :
    prior L k a t e → ¬ word L k a t e := by
  have q := Nat.mul_le_mul_left (2*k) (show 2≤2*t by omega)
  intro b y
  exact ((secondLaws law).e (by omega : 2 ≤ 2*k)
    (by unfold Travel.slot;omega : 2*k < Travel.slot k t (a+e))).mp y |>.1 <| b

#print axioms ordinary
#print axioms birth
#print axioms no_triple
#print axioms excluded
end BCert.RightFlow
