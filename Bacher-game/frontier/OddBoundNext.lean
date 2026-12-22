import OddBoundAdvance
import OddNext

/-! A concrete cutoff for the three-heap row (a,2a+1) with a odd.
    No optimality of the bound is claimed. -/
namespace BCert.OddRow.Bounded
open Multiset
open EvenRay (triple)
variable {L : Set Pos} {a : ℕ}

def limit (a : ℕ) := a + (3*a+2)*(a+1)*((3*a-1)/2)

theorem limit_eq (a : ℕ) : cutoff a (2*a+1) 1 = limit a := by
  unfold cutoff finish limit
  rw [show 2*a+1-a-1=a by omega, show (a+(2*a+1))/2-1=(3*a-1)/2 by omega,
    show 2*(2*a+1)+(a+(2*a+1))*a=(3*a+2)*(a+1) by ring]
  omega

theorem limit_ge (oa : a%2=1) : 3*a+1 ≤ limit a := by
  unfold limit
  have h := Nat.le_mul_of_pos_right (3*a+2) (by omega : 0<a+1)
  have h' := Nat.le_mul_of_pos_right ((3*a+2)*(a+1)) (by omega : 0<(3*a-1)/2)
  omega

/-- Explicit form of `BCert.OddRow.twice_plus_one`. -/
theorem twice_plus_one (law : IsPSet L) (oa : a%2=1) :
    FromOdd L a (2*a+1) (limit a) := by
  by_cases small : a=1
  · subst a
    intro n hn
    unfold triple
    rw [cons_swap (2*1+1) 1]
    exact unit_odd law (by decide : (2*1+1)%2=1) (by omega)
  have cop : a.Coprime (2*a+1) := by rw [Nat.coprime_mul_right_add_right]; simp
  have cols : Bridge L a (2*a+1-a) a := by
    rw [show 2*a+1-a=a+1 by omega]
    exact neighbor_bridge law oa (by omega)
  have seed : triple L a (2*a+1) 1 := by
    unfold triple
    rw [cons_swap 1 (2*a+1)]
    exact (unit_odd law oa (by omega : 0<2*a+1)).mpr (by omega)
  rw [← limit_eq]
  exact advance law oa (by omega) (by omega) cop cols (by omega) (by omega) (by decide) seed

#print axioms limit_eq
#print axioms limit_ge
#print axioms twice_plus_one
end BCert.OddRow.Bounded
