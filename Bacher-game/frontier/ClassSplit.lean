import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A progression split into d disjoint subprogressions. All counts
are finite. We index a progression by its first element and step. -/

structure Cell where
  base : ℕ
  step : ℕ

def root : Cell := ⟨0,1⟩

def Cell.child (c : Cell) (d j : ℕ) : Cell := ⟨c.base+c.step*j,c.step*d⟩

def Cell.has (c : Cell) (x : ℕ) := ∃ i, x=c.base+c.step*i

def Cell.below (c u : Cell) := ∃ d j, j<d ∧ u=c.child d j

variable {c u v : Cell} {d j i k x : ℕ}

theorem nested (c : Cell) (d j k i : ℕ) :
    (c.child d j).child k i = c.child (d*k) (d*i+j) := by
  simp only [Cell.child,Cell.mk.injEq]
  constructor <;> ring

theorem Cell.refl (c : Cell) : c.below c := by
  refine ⟨1,0,by omega,?_⟩
  simp [Cell.child]

theorem Cell.trans (h : c.below u) (g : u.below v) : c.below v := by
  obtain ⟨d,j,b,rfl⟩ := h
  obtain ⟨k,i,a,rfl⟩ := g
  have z := Nat.mul_le_mul_left d (show i+1≤k by omega)
  rw [Nat.mul_succ] at z
  exact ⟨d*k,d*i+j,by omega,nested c d j k i⟩

theorem Cell.subset (h : c.below u) (g : u.has x) : c.has x := by
  obtain ⟨d,j,_,rfl⟩ := h
  obtain ⟨i,rfl⟩ := g
  refine ⟨j+d*i,?_⟩
  simp only [Cell.child]
  ring

theorem Cell.pos (h : c.below u) (hc : 0<c.step) : 0<u.step := by
  obtain ⟨d,j,b,rfl⟩ := h
  exact Nat.mul_pos hc (by omega)

def number (f : ℕ → Prop) (d : ℕ) := ∑ j ∈ range d, if f j then 1 else 0

def count (bad : Cell → Prop) (c : Cell) (d : ℕ) :=
  number (fun j => bad (c.child d j)) d

theorem grouped (f : ℕ → ℕ) (d k : ℕ) :
    ∑ t ∈ range (d*k), f t =
      ∑ j ∈ range d, ∑ i ∈ range k, f (d*i+j) := by
  rw [sum_comm]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,sum_range_add,sum_range_succ,ih]

theorem regroup (bad : Cell → Prop) (c : Cell) (d k : ℕ) :
    count bad c (d*k) = ∑ j ∈ range d, count bad (c.child d j) k := by
  unfold count number
  rw [grouped]
  simp only [nested]

theorem number_le (f : ℕ → Prop) (d : ℕ) : number f d ≤ d := by
  unfold number
  have h : (∑ _ ∈ range d, (1:ℕ))=d := by simp
  apply Nat.le_trans _ h.le
  apply sum_le_sum
  intro i _
  split <;> omega

#print axioms nested
#print axioms regroup
#print axioms number_le
end
end BCert.Cylinder
