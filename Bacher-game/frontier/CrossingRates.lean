import CrossingFreeze

namespace BCert.CrossingTime
open Advance Row12 Row12.Travel Window
variable {L : Set Pos} {k j r a n : Nat}

theorem standard (law : IsPSet L) (big : 36 ≤ k) (res : k%3 ≤ 1)
    (left : k+4 ≤ r+2*(k/3)) : Tail L k (k/3) r := by
  intro x hx
  apply Faster.even law (by omega) (by omega)
  rw [show 2*k-4-1=2*k-5 by omega,
    show Advance.Fast.count (2*k-5) = 2*(k/3) by unfold Advance.Fast.count;omega]
  have h : (2*k-5)*(2*(k/3))+5*(2*(k/3)) = 2*k*(2*(k/3)) := by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
  rw [show 2*(k/3)=2*(k/3-1)+2 by omega,Nat.mul_add (2*k)] at h
  rw [show 2*(k/3)=2*(k/3-1)+2 by omega]
  unfold slot at hx
  omega

theorem unconditional (law : IsPSet L) (big : 36 ≤ k) (res : k%3 ≤ 1)
    (left : k+4 ≤ r+2*(k/3)) (right : r+k/3+7 ≤ k) :
    Ends.atHeap L k r ↔ Travel.sample L k (k/3-1) r := by
  have p : Band k (k/3) r := ⟨by omega,by omega,left,right⟩
  rw [Powers.suffix_agreement law (by omega) (by omega) (by omega)]
  exact exact_step law p ((standard law big res left).ready p)

theorem transfer {f g : Word}
    (h : ∀ r, a ≤ r → r ≤ a+n → (f r ↔ g r)) :
    changes f a n = changes g a n := by
  unfold changes
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,ih (fun r lo hi => h r lo (by omega))]
    have v := iff_congr (h (a+n) (by omega) (by omega)) (h (a+n+1) (by omega) (by omega))
    unfold delta
    by_cases w : f (a+n) ↔ f (a+n+1)
    · rw [if_pos w,if_pos (v.mp w)]
    rw [if_neg w,if_neg (mt v.mpr w)]

theorem fixed_variation (law : IsPSet L) (big : 36 ≤ k) (res : k%3 ≤ 1)
    (left : k+4 ≤ a+2*(k/3)) (right : a+n+k/3+7 ≤ k) :
    changes (Ends.atHeap L k) a n = changes (Travel.sample L k (k/3-1)) a n := by
  apply transfer
  exact fun _ _ _ => unconditional law big res (by omega) (by omega)

theorem chosen_variation (law : IsPSet L)
    (p : Band k j a) (ready : Tail L k j a) (right : a+n+j+9 ≤ k) :
    changes (Ends.atHeap L k) a n = changes (Travel.sample L k (j-1)) a n := by
  apply transfer
  intro r lo hi
  have l := p.left
  exact adaptive law ⟨p.late,p.fit,by omega,by omega⟩
    (ready.forward le_rfl lo) (by omega)

#print axioms standard
#print axioms unconditional
#print axioms fixed_variation
#print axioms chosen_variation
end BCert.CrossingTime
