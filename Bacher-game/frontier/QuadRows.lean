import QuadMachine
import DoublePeriod
import BacherTriple

namespace BCert.Fourfold
open Multiset
open PairWindow (pair)

variable {L : Set Pos} {p z a : ℕ}

def row (L : Set Pos) (p a z : ℕ) : Prop := z ::ₘ a ::ₘ p ::ₘ 0 ∈ L

theorem rule (law : IsPSet L) (hp : 0<p) (ha : p<a) (hz : a<z) :
    row L p a z ↔ ¬row L p (a-p) z ∧ ¬row L p a (z-p) ∧ ¬row L p a (z-a) := by
  have h : ∀ x ∈ [a,p], 0<x := by simp;omega
  have M := large_moves z [a,p] h (by simp;omega) (by omega)
  have Y : children [a,p] = [[a-p,p]] := by
    simp [children,picks,play,max_eq_left ha.le,min_eq_right ha.le,ha.ne']
  change (↑[z,a,p] : Pos) ∈ L ↔ _
  rw [law]
  constructor
  · intro H
    exact ⟨H _ ((M _).mpr (Or.inl ⟨[a-p,p],by simp [Y],rfl⟩)),
      H _ ((M _).mpr (Or.inr ⟨p,by simp,rfl⟩)),
      H _ ((M _).mpr (Or.inr ⟨a,by simp,rfl⟩))⟩
  · rintro ⟨A,B,C⟩ t ht
    rcases (M t).mp ht with ⟨q,m,rfl⟩|⟨x,m,rfl⟩
    · rw [Y,List.mem_singleton] at m
      subst q
      exact A
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact C
      · exact B

noncomputable def code (P : Prop) : Bool := @decide P (Classical.propDecidable _)

private theorem code_yes (P : Prop) : code P = true ↔ P := by
  simp [code]

private theorem code_no (P : Prop) : code P = false ↔ ¬P := by
  simp [code]

private theorem row_two (law : IsPSet L) (hp : 0<p) (hz : 4*p<z) :
    code (row L p (2*p) z) = (code (pair z p ∈ L) && !code (row L p (2*p) (z-2*p))) := by
  have E := DoublePeriod.triple_shift law hp (by omega : 0<z-2*p)
  have R := PairWindow.shift_pair law hp (by omega : 0<z-2*p) 1
  rw [mul_one,Nat.sub_add_cancel (by omega)] at R
  rw [Nat.sub_add_cancel (by omega),← R] at E
  rw [Bool.eq_iff_iff,Bool.and_eq_true,Bool.not_eq_true',code_no,code_yes,code_yes]
  exact E

private theorem step3 (law : IsPSet L) (hp : 0<p) (ha : p<a) (hz : a<z) :
    code (row L p a z) =
      (!(code (row L p (a-p) z) || code (row L p a (z-p)) || code (row L p a (z-a)))) := by
  rw [Bool.eq_iff_iff,code_yes,rule law hp ha hz]
  simp only [Bool.not_eq_true',Bool.or_eq_false_iff,code_no,and_assoc]

noncomputable def atColumn (L : Set Pos) (p z : ℕ) : Bits :=
  ⟨code (pair z p ∈ L),
   code (row L p (2*p) (z-2*p)), code (row L p (2*p) (z-p)),
   code (row L p (3*p) (z-3*p)), code (row L p (3*p) (z-2*p)), code (row L p (3*p) (z-p)),
   code (row L p (4*p) (z-4*p)), code (row L p (4*p) (z-3*p)),
   code (row L p (4*p) (z-2*p)), code (row L p (4*p) (z-p))⟩

theorem tick (law : IsPSet L) (hp : 0<p) (hz : 4*p<z) :
    atColumn L p (z+p) = move (atColumn L p z) := by
  have pair_flip : code (pair (z+p) p ∈ L) = !code (pair z p ∈ L) := by
    rw [Bool.eq_iff_iff,Bool.not_eq_true',code_no,code_yes]
    exact PairWindow.subtract law z p (by omega) hp
  have y3 := step3 law hp (by omega : p<3*p) (by omega : 3*p<z)
  have y4 := step3 law hp (by omega : p<4*p) hz
  rw [show 3*p-p=2*p by omega] at y3
  rw [show 4*p-p=3*p by omega] at y4
  unfold move atColumn
  dsimp only
  rw [pair_flip, show z+p-4*p=z-3*p by omega,show z+p-3*p=z-2*p by omega,
      show z+p-2*p=z-p by omega, Nat.add_sub_cancel, y4,y3,row_two law hp hz]

private theorem run_spec (law : IsPSet L) (hp : 0<p) (hz : 4*p<z) (k : ℕ) :
    run k (atColumn L p z) = atColumn L p (z+k*p) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run,ih,Nat.succ_mul,← Nat.add_assoc,tick law hp (by omega)]

theorem quadruple_row (law : IsPSet L) (hp : 0<p) (hz : 13*p<z) :
    row L p (4*p) (z+8*p) ↔ row L p (4*p) z := by
  have eq := settles (atColumn L p (z-9*p))
  rw [run_spec law hp (by omega),run_spec law hp (by omega)] at eq
  change code (row L p (4*p) (z-9*p+10*p-p)) =
    code (row L p (4*p) (z-9*p+18*p-p)) at eq
  rw [show z-9*p+10*p-p=z by omega,show z-9*p+18*p-p=z+8*p by omega,
    Bool.eq_iff_iff,code_yes,code_yes] at eq
  exact eq.symm

#print axioms rule
#print axioms tick
#print axioms quadruple_row
end BCert.Fourfold
