import BeltCopy
import PackGame
import ForceBalance

/-! Every interval inside this suffix has at most one additional
change. The signed statement counts exactly which shifts are lost. -/
namespace BCert.Late
open Counterflow Window Window.Scan Row12 Row12.Powers
variable {L : Set Pos} {q k r h a n : ℕ}

theorem sampleCopy (law : IsPSet L) (p : Belt q r h) :
    let v := Travel.sample L (3*q+1) q
    ¬ (v r ↔ v (r-1)) → (v r ↔ Travel.sample L (3*q+1) (q-1) r) := by
  have band := p.band
  have b := p.big
  let w := tile (Early.board L) q r
  have core : ¬ (w.E 0 1 24 ↔ w.E 0 1 22) → (w.E 0 1 24 ↔ w.E 0 3 24) := by
    have u := view (temperature law) p
    rcases band with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact middle w u
    exact outer w u
  have e0 : point q r 1 24 = Travel.slot (3*q+1) q r := by
    unfold point Travel.slot
    rw [show 2*q+1-1=2*q by omega, Nat.mul_comm (2*q),show 2*(3*q+1)=6*q+2 by omega]
    omega
  have e1 : point q r 1 22 = Travel.slot (3*q+1) q (r-1) := by
    unfold point Travel.slot
    rw [show 2*q+1-1=2*q by omega, Nat.mul_comm (2*q),show 2*(3*q+1)=6*q+2 by omega]
    omega
  have e2 : point q r 3 24 = Travel.slot (3*q+1) (q-1) r := by
    unfold point Travel.slot
    rw [show 2*q+1-3=2*(q-1) by omega, Nat.mul_comm (2*(q-1)),
      show 2*(3*q+1)=6*q+2 by omega]
    omega
  simp only [w,tile,Nat.sub_zero,e0,e1,e2,show 6*q+2=2*(3*q+1) by omega] at core
  exact core

theorem sameRight (law : IsPSet L) (big : 37≤k) (res : k%3=1)
    (lo : k/3+3≤r) (fit : r<k)
    (flip : ¬ (Ends.atHeap L k r ↔ Ends.atHeap L k (r-1))) :
    Ends.atHeap L k r ↔ Travel.sample L k (k/3-1) r := by
  have x := suffix_agreement law (by omega : 12≤k) fit (by omega)
  have y := suffix_agreement law (by omega : 12≤k) (by omega : r-1<k) (by omega)
  rw [x,y] at flip
  rw [x]
  let q := k/3
  obtain ⟨h,hq⟩ : ∃ h, Belt q r h := by
    by_cases z : r≤2*q+1
    · exact ⟨1,by unfold q;omega,.inl ⟨rfl,lo,z⟩⟩
    exact ⟨2,by unfold q;omega,.inr ⟨rfl,by omega,by unfold q;omega⟩⟩
  have ready := sampleCopy law hq
  rw [show 3*q+1=k by unfold q;omega] at ready
  exact ready flip

theorem noPush (law : IsPSet L) (big : 37≤k) (res : k%3=1)
    (lo : k/3+2 ≤ a) (fit : a+n < k) :
    total (push (Travel.sample L k (k/3-1)) (Ends.atHeap L k)) a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,ih (by omega),Nat.zero_add,push,if_neg]
    intro h
    have x := sameRight law big res (by omega : k/3+3 ≤ a+n+1) (by omega)
      (by rw [Nat.add_sub_cancel]; exact fun eq => h.2.2 eq.symm)
    exact h.2.2 (h.2.1.trans (h.1.trans x.symm))

theorem accounting (law : IsPSet L) (big : 37≤k) (res : k%3=1)
    (lo : k/3+2 ≤ a) (fit : a+n < k) :
    let u := Travel.sample L k (k/3-1)
    let f := Ends.atHeap L k
    changes f a n + diff f u (a+n) + 2*total (erase u f) a n =
      changes u a n + diff f u a := by
  have h := exactCost (Travel.sample L k (k/3-1)) (Ends.atHeap L k) a n
  rwa [noPush law big res lo fit,Nat.mul_zero,Nat.add_zero] at h

theorem cap (law : IsPSet L) (big : 37≤k) (res : k%3=1)
    (lo : k/3+2 ≤ a) (fit : a+n < k) :
    changes (Ends.atHeap L k) a n ≤ changes (Travel.sample L k (k/3-1)) a n + 1 := by
  have h := accounting law big res lo fit
  dsimp only at h
  have top : diff (Ends.atHeap L k) (Travel.sample L k (k/3-1)) a ≤ 1 := by
    unfold diff;split <;> decide
  omega

#print axioms sampleCopy
#print axioms sameRight
#print axioms noPush
#print axioms accounting
#print axioms cap
end BCert.Late
