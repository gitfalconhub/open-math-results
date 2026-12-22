import RayWitness
import Rigidity

/- Small exact rows used to delimit the coprime even-anchor result. -/
namespace BCert.EvenRay
open Multiset
variable {L : Set Pos} {n : ℕ}

private theorem mask_one (law : IsPSet L) (pn : 0<n) :
    triple L 4 1 n ↔ n%8=0 ∨ n%8=2 := by
  unfold triple
  rw [cons_swap n 1,cons_swap n 4]
  change BacherTriple.tri 1 4 n ∈ L ↔ _
  rw [BacherTriple.triple_outcome law (by decide : 0<4) pn]
  change (4%2=1 ∧ n%2=1) ∨ (4%2=0 ∧ n%2=0 ∧ PairWindow.pair 4 n ∈ L) ↔ _
  by_cases e : n%2=0
  · obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero e
    have eq : PairWindow.pair 4 n ∈ L ↔ PairWindow.pair 2 k ∈ L := by
      rw [hk]
      exact BacherScaling.scale_iff (by decide : 0<2) law (PairWindow.pair 2 k)
    rw [eq,Two.pair_two law (by omega)]
    omega
  omega

theorem four_five (law : IsPSet L) (pn : 0<n) :
    triple L 4 5 n ↔ n=4 ∨ 5≤n%8 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases le : n≤5
    · rw [core45 law pn le];omega
    rw [options law (by decide : 0<4) (by decide : 4<5) (by omega : 5<n),
      show 5-4=1 by decide,mask_one law pn,
      ih (n-4) (by omega) (by omega),ih (n-5) (by omega) (by omega)]
    omega

theorem five_nine (law : IsPSet L) (pn : 0<n) :
    triple L 5 9 n ↔ n≠4 ∧ n%16≤4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases le : n≤9
    · rw [core59 law pn le];omega
    have swap : triple L 5 (9-5) n ↔ triple L 4 5 n := by
      unfold triple
      rw [show 9-5=4 by decide,cons_swap 4 5]
    rw [options law (by decide : 0<5) (by decide : 5<9) (by omega : 9<n),
      swap,four_five law pn,ih (n-5) (by omega) (by omega),ih (n-9) (by omega) (by omega)]
    omega

#print axioms four_five
#print axioms five_nine
end BCert.EvenRay
