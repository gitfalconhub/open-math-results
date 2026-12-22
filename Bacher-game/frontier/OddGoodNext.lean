import OddNext

/- Direct consequences for every good set containing one of the scaled
   pairs. No constraint on its other members is assumed. -/
namespace BCert.OddRow
open Multiset
open EvenRay (triple)
open PairWindow (pair)
variable {L : Set Pos} {a k : ℕ}

theorem next_pair (law : IsPSet L) (oa : a%2=1) : pair (3*a+1) a ∈ L := by
  have h := PairWindow.shift_pair law (by omega : 0<a) (by omega : 0<a+1) 1
  rw [Nat.mul_one, show a+1+2*a=3*a+1 by omega] at h
  exact h.mpr (neighbor_pair law oa)

theorem next_bridge (law : IsPSet L) (oa : a%2=1) :
    ∃ J≥3*a+1, Bridge L a (3*a+1) J := by
  obtain ⟨N,h⟩ := twice_plus_one law oa
  refine ⟨max (3*a+1) N, le_max_left _ _, ?_⟩
  apply bridge law oa (by omega) (by omega) (le_max_left _ _) (Or.inr ⟨by omega,next_pair law oa⟩)
  rw [show 3*a+1-a=2*a+1 by omega]
  exact fun _ hn => h _ (by omega)

/-- The threshold is uniform over positive scales and all other members. -/
theorem next_obstruction (oa : a%2=1) :
    ∃ J≥3*a+1, ∀ k>0, ∀ S : Set ℕ, Good S → k*a ∈ S → k*(3*a+1) ∈ S →
      ∀ x>J, k*x ∈ S → x%2=0 := by
  obtain ⟨L,law⟩ := BCert.exists_game
  obtain ⟨J,high,cols⟩ := next_bridge law oa
  refine ⟨J,high,?_⟩
  intro k hk S g u v x hx h
  have z : Good {n | k*n ∈ S} := pull g hk
  have hit := z L law {x,3*a+1,a} (by simp) (by
    intro y hy
    change y ∈ ({x,3*a+1,a} : Finset ℕ) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact h
    · exact v
    · exact u)
  rw [Finset.insert_val_of_notMem (by simp; omega),
    Finset.insert_val_of_notMem (by simp; omega), Finset.singleton_val] at hit
  by_contra bad
  exact cols.gone.2 x hx (by omega) hit

#print axioms next_pair
#print axioms next_bridge
#print axioms next_obstruction
end BCert.OddRow
