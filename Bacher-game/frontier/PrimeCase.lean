import Partners
import TableProof
import Mathlib.Tactic.NormNum.Prime

/-!
One concrete common prime for six separate four-element sets.
The finite outcomes use the existing table and Lean's native evaluator.
-/
namespace BCert.Row12.UnitRows
open Multiset
open PairWindow (pair)

private def sixRows := [5,7,9,11,13,17]

private def lookup (k : ℕ) : Bool :=
  readAt table [k] (22469%(2*k)+2*k) == some true &&
  readAt table [4*k,2,1] 89876 == some true

private theorem concrete : sixRows.all lookup = true := by native_decide

private theorem pairPeriod {L : Set Pos} {k r : ℕ} (law : IsPSet L) (pk : 0 < k) (pr : 0 < r) (j : ℕ) :
    pair k (r+2*k*j) ∈ L ↔ pair k r ∈ L := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,show r+(2*k*j+2*k)=r+2*k*j+k+k by omega,
      PairWindow.swap,PairWindow.subtract law _ _ (by omega) pk,
      PairWindow.subtract law _ _ (by omega) pk,PairWindow.swap,not_not,ih]

theorem checkPrime : Nat.Prime 22469 := by norm_num

theorem sharedExample :
    ∀ k∈({5,7,9,11,13,17} : Finset ℕ), Good (members [89876,4*k,2,1]) := by
  obtain ⟨L,law⟩ := exists_game
  intro k hk
  have mem : k ∈ sixRows := by simpa [sixRows] using hk
  have bits := List.all_eq_true.mp concrete k mem
  simp only [lookup,Bool.and_eq_true,beq_iff_eq] at bits
  have a := (sound law table_valid _ _ _ _ rfl bits.1).mpr rfl
  have b := (sound law table_valid _ _ _ _ rfl bits.2).mpr rfl
  simp at hk
  change Good (members [4*22469,4*k,2,1])
  rw [Row12.joint_iff law (by omega) (by omega)]
  constructor
  · have pk : 0<k := by omega
    let r:=22469%(2*k)
    have pr : 0<r := by
      have eq : r ≡ 22469 [MOD 2*k] := by unfold r;unfold Nat.ModEq;rw [Nat.mod_mod]
      have odd : r%2=1 := eq.of_mul_right k
      omega
    have hit : pair k (r+2*k*1) ∈ L := by
      rw [PairWindow.swap,Nat.mul_one]
      exact a
    have next := (pairPeriod law pk pr (22469/(2*k))).mpr ((pairPeriod law pk pr 1).mp hit)
    unfold r at next
    rw [Nat.mod_add_div] at next
    exact next
  · unfold E P
    rw [← Nat.mul_assoc 2 2,← Nat.mul_assoc 2 2]
    exact b

#print axioms checkPrime
#print axioms sharedExample
end BCert.Row12.UnitRows
