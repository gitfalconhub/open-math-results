import OddLeast

/- Direct two- and three-element tests, including the fresh heap at
   arbitrary common scale. The new heap is allowed to be off that grid
   in the unscaled full-test equivalence. -/
namespace BCert.Tests
open Multiset
open PairWindow (pair)
open EvenRay (triple)
variable {L : Set Pos} {a b x k : ℕ}

private theorem single (law : IsPSet L) (z : ℕ) : z ::ₘ 0 ∈ L := by
  rw [law]
  rintro _ ⟨u,v,sel,_⟩
  have small := card_le_card sel
  simp at small

theorem two (law : IsPSet L) (lt : a<b) : Good (members [b,a]) ↔ pair b a ∈ L := by
  have empty : Good (members []) := by
    intro _ _ U nonempty sub
    obtain ⟨z,hz⟩ := nonempty
    exact False.elim (List.not_mem_nil (sub hz))
  rw [extension_tests law [a] (by simp) (by simp [lt.ne']),
    extension_tests law [] (by simp) (by simp), List.sublists_nil,List.sublists_singleton]
  simp only [List.forall_mem_cons]
  exact ⟨fun h => h.2.2.1,fun h => ⟨⟨empty,single law _,by simp⟩,single law _,h,by simp⟩⟩

theorem three (law : IsPSet L) (lt : a<b) (hi : b<x) :
    Good (members [x,b,a]) ↔
      pair b a ∈ L ∧ pair x b ∈ L ∧ pair x a ∈ L ∧ triple L a b x := by
  rw [extension_tests law [b,a] (by simp [lt.ne']) (by simp;omega),two law lt,
    show [b,a].sublists = [[],[b],[a],[b,a]] from rfl]
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨w,_,p,q,r,_⟩
    exact ⟨w,p,q,r⟩
  rintro ⟨w,p,q,r⟩
  exact ⟨w,single law _,p,q,r,by simp⟩

theorem scale_two (hk : 0<k) (lt : a<b) :
    Good (members [k*b,k*a]) ↔ Good (members [b,a]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [two law lt,two law (Nat.mul_lt_mul_of_pos_left lt hk)]
  exact BacherScaling.scale_iff hk law (pair b a)

theorem scale_three (hk : 0<k) (lt : a<b) (hi : b<x) :
    Good (members [k*x,k*b,k*a]) ↔ Good (members [x,b,a]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [three law lt hi,three law (Nat.mul_lt_mul_of_pos_left lt hk)
      (Nat.mul_lt_mul_of_pos_left hi hk)]
  exact and_congr (BacherScaling.scale_iff hk law (pair b a))
    (and_congr (BacherScaling.scale_iff hk law (pair x b))
    (and_congr (BacherScaling.scale_iff hk law (pair x a))
      (BacherScaling.scale_iff hk law (x ::ₘ b ::ₘ a ::ₘ 0))))

theorem subset_three {S : Set ℕ} (good : Good S) (ha : a∈S) (hb : b∈S) (hx : x∈S) :
    Good (members [x,b,a]) := by
  intro K law U ne inc
  apply good K law U ne
  intro z hz
  have h : z ∈ [x,b,a] := inc hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> assumption

#print axioms two
#print axioms three
#print axioms scale_two
#print axioms scale_three
#print axioms subset_three
end BCert.Tests
