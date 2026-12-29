import CrossingBoot

namespace BCert.CrossingTime
open Advance Row12 Row12.Travel
variable {L : Set Pos} {k j r n : Nat}

theorem periodic (law : IsPSet L) (p : Band k j r) (ready : Tail L k j r)
    (hi : j+2≤n) :
    Travel.sample L k (n+1) r ↔ Travel.sample L k n r := by
  have a := p.late
  have b := p.fit
  let x := slot k n r
  have ge : (2*k-1)*(2*j+4)+1 ≤ x+2*k := by
    have m := Nat.mul_le_mul (show 2*k-1 ≤ 2*k by omega)
      (show 2*j+4≤2*n by omega)
    unfold x slot
    omega
  have ev : x%2=0 := by simp [x,slot,Nat.mul_mod,Nat.add_mod]
  have h (z : Nat) (hz : x+2*k ≤ z) (even : z%2=0) :
      E L (2*k) z ↔ ¬ E L (2*k) (z-2*k) :=
    (evenOn (boot law p ready z (ge.trans hz)) (by omega) even).1
  have eq : slot k (n+1) r = x+2*k+2*k := by unfold x slot;ring
  unfold Travel.sample
  rw [eq,h _ (by omega) (by omega),Nat.add_sub_cancel,
    h _ le_rfl (by omega),Nat.add_sub_cancel,not_not]

theorem across (law : IsPSet L) (p : Band k j r) (ready : Tail L k j r)
    (hi : j+2≤n) :
    Travel.sample L k n r ↔ Travel.sample L k (j+2) r := by
  induction hi with
  | refl => rfl
  | step h ih => exact (periodic law p ready h).trans ih

/-- The reading time may depend on the site. It does not need
to be within a bounded distance of the usual final time. -/
theorem adaptive (law : IsPSet L) (p : Band k j r) (ready : Tail L k j r)
    (margin : r+j+9 ≤ k) :
    Ends.atHeap L k r ↔ Travel.sample L k (j-1) r := by
  have a := p.late
  have b := p.fit
  have l := p.left
  have step (t : Nat) (lo : j ≤ t) (hi : t ≤ j+2) (fit : 3*t ≤ k) :
      Travel.sample L k t r ↔ Travel.sample L k (t-1) r := by
    have w : Band k t r := ⟨by omega,fit,by omega,by omega⟩
    exact exact_step law w ((ready.forward lo le_rfl).ready w)
  rw [Powers.suffix_agreement law (by omega) (by omega) (by omega)]
  by_cases h : k/3=j
  · rw [h]
    exact step j le_rfl (by omega) b
  have u := (step (j+1) (by omega) (by omega) (by omega)).trans
    (step j le_rfl (by omega) b)
  by_cases h' : k/3=j+1
  · rw [h']
    exact u
  exact (across law p ready (by omega : j+2≤k/3)).trans
    ((step (j+2) (by omega) le_rfl (by omega)).trans u)

#print axioms periodic
#print axioms adaptive
end BCert.CrossingTime
