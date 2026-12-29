import GridMask

namespace BCert.GridProof
open Multiset

/-! A rectangular witness for the rules describes the game on the
whole rectangle. The order is the sum of the coordinates, then the
number and size of the fixed heaps. -/
variable {x y n u v w : Nat} {f g : Grid} {L : Set Pos}

def prior (f g : Grid) (x y : Nat) :=
  ∀ a b, a≤x → b≤y → a+b<x+y → (f a b ↔ g a b)

theorem take_congr (h : prior f g x y) {d : Nat} (hd : 0<d) :
    take f d x y ↔ take g d x y := by
  apply or_congr <;> apply and_congr_right <;> intro k <;> apply h <;> omega

theorem direct_congr (h : prior f g x y) : direct f x y ↔ direct g x y := by
  refine or_congr ?_ (take_congr h (by decide))
  unfold cross
  apply or_congr <;> apply and_congr_right <;> intro a <;>
    apply and_congr_right <;> intro b <;> apply h <;> omega

theorem correct (law : IsPSet L) (hn : n≤640)
    (a : fits u (near u n) n) (b : fits v (near v n ||| u) n)
    (c : fits w (near w n ||| (flat w n 2 ||| v)) n)
    (hx : x<n) (hy : y<640) :
    (value L one x y ↔ pix u x y) ∧ (value L two x y ↔ pix v x y) ∧
    (value L seed x y ↔ pix w x y) := by
  suffices ∀ m i j, i+j=m → i<n → j<640 →
      (value L one i j ↔ pix u i j) ∧ (value L two i j ↔ pix v i j) ∧
      (value L seed i j ↔ pix w i j) from this _ x y rfl hx hy
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro i j e hi hj
    have p : prior (value L one) (pix u) i j :=
      fun l r _ _ _ => (ih (l+r) (by omega) l r rfl (by omega) (by omega)).1
    have q : prior (value L two) (pix v) i j :=
      fun l r _ _ _ => (ih (l+r) (by omega) l r rfl (by omega) (by omega)).2.1
    have z : prior (value L seed) (pix w) i j :=
      fun l r _ _ _ => (ih (l+r) (by omega) l r rfl (by omega) (by omega)).2.2
    have h : value L one i j ↔ pix u i j := by
      rw [at_one law,at_fits a hi hj,at_near hn hi hj,direct_congr p]
    have k : value L two i j ↔ pix v i j := by
      rw [at_two law,at_fits b hi hj,at_or,at_near hn hi hj,direct_congr q,h]
    refine ⟨h,k,?_⟩
    rw [at_seed law,at_fits c hi hj,at_or,at_or,at_near hn hi hj,at_flat hi hj,
      direct_congr z,take_congr z (by decide : 0<2),k]

#print axioms correct
end BCert.GridProof
