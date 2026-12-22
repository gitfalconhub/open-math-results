import OddTrack

/- Along the progression with difference 3a+1 there is no waiting
   time for the exact pattern on multiples. -/
namespace BCert.OddRow
open EvenRay (triple)
open PairWindow (pair)
variable {L : Set Pos} {a d J : ℕ}

theorem next_multiple (law : IsPSet L) (oa : a%2=1) (hd : d=3*a+1)
    (m : ℕ) (pos : 0 < m) :
    triple L a d (d*m) ↔ m%2=0 := by
  have pa : 0<a := by omega
  have fail : pair (2*a+1) a ∉ L := by
    have h := next_pair law oa
    rw [show 3*a+1=2*a+1+a by omega,PairWindow.subtract law _ _ (by omega) pa] at h
    exact h
  rw [show d=a+(2*a+1) by omega]
  apply multiples_sum law pa (by omega) fail _ m pos
  intro j
  rw [show 2*a+1-a=a+1 by omega]
  apply neighbor_odd law oa
  exact (parity_add (r:=2*a+1) (by omega : (a+(2*a+1))%2=0) j).trans (by omega)

theorem next_aligned (law : IsPSet L) (oa : a%2=1) (hd : d=3*a+1) (J : ℕ) :
    ∃ u>J, 2*d ∣ u ∧ triple L a d u := by
  have le := Nat.le_mul_of_pos_left (J+1) (by omega : 0<2*d)
  refine ⟨2*d*(J+1),by omega,dvd_mul_right _ _,?_⟩
  rw [show 2*d*(J+1)=d*(2*(J+1)) by ring]
  exact (next_multiple law oa hd _ (by omega)).mpr (by omega)

#print axioms next_multiple
#print axioms next_aligned
end BCert.OddRow
