import Row12Defs
import PairWindow
import BacherTriple
import Scaling

/- Full hereditary test at 1, 2, 4p, 4q. The triples reduce by the
   scaled anchored classification from UlteriorAI's R1 on MO 401753. -/
namespace BCert.Row12
open Multiset
variable {L : Set Pos} {a x y p q : ℕ}

private theorem single (law : IsPSet L) (z : ℕ) : z ::ₘ 0 ∈ L := by
  rw [law]
  rintro _ ⟨u,v,sel,_⟩
  have small := card_le_card sel
  simp at small

private theorem ratio (law : IsPSet L) (pa : 0<a) (px : 0<x) (hx : 2*a ∣ x) :
    x ::ₘ a ::ₘ 0 ∈ L := by
  obtain ⟨k,hk⟩ := hx
  rw [Nat.mul_comm 2 a,Nat.mul_assoc] at hk
  have pk : 0<2*k := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hk; omega)
  rw [cons_swap x a,hk]
  exact BacherTriple.even_ratio_pair law pa pk (by omega)

private theorem aligned (law : IsPSet L) (pa : 0<a) (px : 0<x) (py : 0<y)
    (hx : 2*a ∣ x) (hy : 2*a ∣ y) :
    y ::ₘ x ::ₘ a ::ₘ 0 ∈ L ↔ y ::ₘ x ::ₘ 0 ∈ L := by
  rw [cons_swap x a,cons_swap y a]
  change BacherTriple.tri a y x ∈ L ↔ BacherTriple.du y x ∈ L
  obtain ⟨j,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  rw [Nat.mul_comm 2 a,Nat.mul_assoc] at px py ⊢
  rw [Nat.mul_assoc]
  have pj : 0<2*j := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at px; omega)
  have pk : 0<2*k := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at py; omega)
  rw [BacherTriple.scaled_triple_outcome law pa pk pj]
  simp

private theorem initial (law : IsPSet L) : Good (members [2,1]) := by
  have empty : Good (members []) := by
    intro _ _ U ne sub
    obtain ⟨z,hz⟩ := ne
    exact False.elim (List.not_mem_nil (sub hz))
  rw [extension_tests law [1] (by simp) (by simp),extension_tests law [] (by simp) (by simp),
    List.sublists_nil,List.sublists_singleton]
  simp only [List.forall_mem_cons]
  exact ⟨⟨empty,single law 1,by simp⟩,single law 2,
    ratio (x:=2) (a:=1) law (by decide) (by decide) (by decide),by simp⟩

private theorem first_three (law : IsPSet L) (hp : 0<p) :
    Good (members [4*p,2,1]) := by
  rw [extension_tests law [2,1] (by decide) (by simp; omega),
    show [2,1].sublists = [[],[2],[1],[2,1]] from rfl]
  simp only [List.forall_mem_cons]
  have both := ratio law (by decide : 0<2) (by omega : 0<4*p) (by omega)
  exact ⟨initial law,single law (4*p),both,
    ratio (a:=1) (x:=4*p) law (by decide) (by omega) (by omega),
    (aligned (a:=1) (x:=2) (y:=4*p) law (by decide) (by decide) (by omega)
      (by decide) (by omega)).mpr both, by simp⟩

/-- Exactly two tests remain among the fifteen nonempty subsets. -/
theorem joint_iff (law : IsPSet L) (hp : 0<p) (lt : p<q) :
    Good (members [4*q,4*p,2,1]) ↔ PairWindow.pair p q ∈ L ∧ E L (2*p) (2*q) := by
  have pair : 4*q ::ₘ 4*p ::ₘ 0 ∈ L ↔ PairWindow.pair p q ∈ L := by
    rw [PairWindow.swap p q]
    exact BacherScaling.scale_iff (by decide : 0<4) law (PairWindow.pair q p)
  have full : 4*q ::ₘ 4*p ::ₘ 2 ::ₘ 1 ::ₘ 0 ∈ L ↔ E L (2*p) (2*q) := by
    unfold E P
    rw [←Nat.mul_assoc,←Nat.mul_assoc]
  rw [extension_tests law [4*p,2,1] (by simp;omega) (by simp;omega),
    show [4*p,2,1].sublists =
      [[],[4*p],[2],[4*p,2],[1],[4*p,1],[2,1],[4*p,2,1]] from rfl]
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨_,_,test,_,_,_,_,_,all,_⟩
    exact ⟨pair.mp test,full.mp all⟩
  rintro ⟨test,all⟩
  have both := pair.mpr test
  have two := ratio law (by decide : 0<2) (by omega : 0<4*q) (by omega)
  exact ⟨first_three law hp,single law (4*q),both,two,
    (aligned (a:=2) (x:=4*p) (y:=4*q) law (by decide) (by omega) (by omega)
      (by omega) (by omega)).mpr both,
    ratio (a:=1) (x:=4*q) law (by decide) (by omega) (by omega),
    (aligned (a:=1) (x:=4*p) (y:=4*q) law (by decide) (by omega) (by omega)
      (by omega) (by omega)).mpr both,
    (aligned (a:=1) (x:=2) (y:=4*q) law (by decide) (by decide) (by omega)
      (by decide) (by omega)).mpr two,
    full.mpr all,by simp⟩

#print axioms joint_iff
end BCert.Row12
