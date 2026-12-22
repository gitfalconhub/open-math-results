import OddThree
import Scaling

/- Applying the anchor-three mask to all seven nonempty subsets, with
   a common arbitrary dilation. The fresh heap in this theorem is on
   the same scale, x*k. -/
namespace BCert.OddGood
open Multiset
open PairWindow (pair pair_same)
open EvenRay (triple)
open OddRow (FromOdd Bridge)
variable {L : Set Pos} {d k x J : ℕ}

def Pass (k d x : ℕ) : Prop := Good (members [k*x,k*d,k*3])

private theorem single (law : IsPSet L) (z : ℕ) : z ::ₘ 0 ∈ L := by
  rw [law]
  rintro _ ⟨u,v,sel,_⟩
  have small := card_le_card sel
  simp at small

private theorem scaled_pair (law : IsPSet L) (hk : 0<k) (x y : ℕ) :
    pair (k*x) (k*y) ∈ L ↔ pair x y ∈ L :=
  BacherScaling.scale_iff hk law (pair x y)

theorem base (law : IsPSet L) (hk : 0<k) (hd : d%6=4) :
    Good (members [k*d,k*3]) := by
  have ne : k*d ≠ k*3 := fun h => by have := Nat.mul_left_cancel hk h;omega
  have empty : Good (members []) := by
    intro _ _ U nonempty sub
    obtain ⟨z,hz⟩ := nonempty
    exact False.elim (List.not_mem_nil (sub hz))
  rw [extension_tests law [k*3] (by simp) (by simp [ne]),
    extension_tests law [] (by simp) (by simp), List.sublists_nil,List.sublists_singleton]
  simp only [List.forall_mem_cons]
  exact ⟨⟨empty,single law _,by simp⟩,single law _,
    (scaled_pair law hk d 3).mpr (OddRow.pair_three law hd),by simp⟩

theorem pass_iff (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (high : d<x) :
    Pass k d x ↔ pair x d ∈ L ∧ pair x 3 ∈ L ∧ triple L 3 d x := by
  have inj : Function.Injective (k*·) := fun _ _ h => Nat.mul_left_cancel hk h
  have ne : k*d ≠ k*3 := fun h => by have := inj h;omega
  have f : k*x ∉ [k*d,k*3] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (u|u) <;> have := inj u <;> omega
  have t : k*x ::ₘ k*d ::ₘ k*3 ::ₘ 0 ∈ L ↔ triple L 3 d x :=
    BacherScaling.scale_iff hk law (x ::ₘ d ::ₘ 3 ::ₘ 0)
  unfold Pass
  rw [extension_tests law [k*d,k*3] (by simp [ne]) f,
    show [k*d,k*3].sublists = [[],[k*d],[k*3],[k*d,k*3]] from rfl]
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨_,_,a,b,c,_⟩
    exact ⟨(scaled_pair law hk x d).mp a,(scaled_pair law hk x 3).mp b,t.mp c⟩
  · rintro ⟨a,b,c⟩
    exact ⟨base law hk hd,single law _,(scaled_pair law hk x d).mpr a,
      (scaled_pair law hk x 3).mpr b,t.mpr c,by simp⟩

theorem even_three (law : IsPSet L) (px : 0<x) (ex : x%2=0) :
    pair x 3 ∈ L ↔ x%6≠2 := by
  by_cases h : x%6=4
  · exact iff_of_true (OddRow.pair_three law h) (by omega)
  by_cases h0 : x%6=0
  · have p : pair 6 3 ∈ L :=
      (PairWindow.subtract law 3 3 (by decide) (by decide)).mpr (PairWindow.diag law 3 (by decide))
    exact iff_of_true ((pair_same law (by decide : 0<3) px (by decide : 0<6) h0).mpr p)
      (by omega)
  have mod2 : x%6=2 := by omega
  have p21 : pair 2 1 ∈ L := (PairWindow.subtract law 1 1 (by decide) (by decide)).mpr
    (PairWindow.diag law 1 (by decide))
  have neg : pair 2 3 ∉ L := by
    rw [PairWindow.swap]
    exact fun h' => (PairWindow.subtract law 1 2 (by decide) (by decide)).mp h'
      (by rw [PairWindow.swap];exact p21)
  exact iff_of_false (fun y => neg ((pair_same law (by decide : 0<3) px
    (by decide : 0<2) mod2).mp y)) (by omega)

theorem test (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (gone : OddRow.Stop L 3 d J) (high : J<x) :
    Pass k d x ↔ x%2=0 ∧ x%6≠2 ∧ pair x d ∈ L ∧ triple L 3 d x := by
  rw [pass_iff law hk hd (by omega : d<x)]
  constructor
  · rintro ⟨p,q,u⟩
    have ev : x%2=0 := by
      by_contra bad
      exact gone.2 x high (by omega) u
    exact ⟨ev,(even_three law (by omega) ev).mp q,p,u⟩
  rintro ⟨ev,h,p,u⟩
  exact ⟨p,(even_three law (by omega) ev).mpr h,u⟩

#print axioms base
#print axioms pass_iff
#print axioms test
end BCert.OddGood
