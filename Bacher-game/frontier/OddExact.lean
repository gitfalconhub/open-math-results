import OddTrackNext
import OddFamilyBase

/- Exact all-subsets test on every larger multiple of the second member,
   with no unspecified threshold. -/
namespace BCert.OddFamily
open PairWindow (pair)
variable {L : Set Pos} {a d k m : ℕ}

private theorem drop (law : IsPSet L) (oa : a%2=1) (hd : d=3*a+1)
    (pos : 0 < m) (ev : m%2=0) : pair (d*m) a ∈ L ↔ pair m a ∈ L := by
  obtain ⟨r,e⟩ := Nat.dvd_of_mod_eq_zero ev
  have eq : d*m=m+2*a*(3*r) := by rw [e,hd]; ring
  rw [eq]
  exact PairWindow.shift_pair law (by omega) pos (3*r)

theorem on_multiples (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (gt : 1 < m) :
    Good (members [k*(d*m),k*d,k*a]) ↔ m%2=0 ∧ pair m a ∈ L := by
  have pd : 0<d := by omega
  have high : d < d*m := by simpa using Nat.mul_lt_mul_of_pos_left gt pd
  have y : pair d (d*m) ∈ L ↔ m%2=0 := by
    rw [Nat.mul_comm d m]
    exact PairWindow.scaled_pair law pd (by omega)
  change Pass k a d (d*m) ↔ _
  rw [pass_iff law hk oa hd high,OddRow.next_multiple law oa hd m (by omega),
    PairWindow.swap (d*m) d,y]
  by_cases ev : m%2=0
  · rw [drop law oa hd (by omega) ev]
    simp [ev]
  simp [ev]

theorem every_aligned (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (pos : 0 < m) :
    Good (members [k*(2*a*d*m),k*d,k*a]) := by
  obtain ⟨L,law⟩ := BCert.exists_game
  have pa : 0<a := by omega
  have am : 0<a*m := Nat.mul_pos pa pos
  rw [show 2*a*d*m=d*(2*(a*m)) by ring, on_multiples law hk oa hd (by omega)]
  refine ⟨by omega,?_⟩
  rw [show 2*(a*m)=2*m*a by ring,PairWindow.swap]
  exact (PairWindow.scaled_pair law pa (by omega : 0 < 2*m)).mpr (by omega)

#print axioms on_multiples
#print axioms every_aligned
end BCert.OddFamily
