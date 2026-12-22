import OddThree
import Scaling
import Rigidity

/- The pair with an odd heap a passes on exactly (a+1)/2 of the even
   residues modulo 2a. This proof uses PairWindow.reflect twice. -/
namespace BCert.OddFamily
open PairWindow (pair)
variable {L : Set Pos} {a x y : ℕ}

noncomputable def bit (p : Prop) : ℕ := by
  classical
  exact if p then 1 else 0

private theorem reflected (law : IsPSet L) (oa : a%2=1) (px : 0<x) (py : 0<y)
    (ex : x%2=0) (sum : x+y=2*a) :
    bit (pair x a ∈ L) + bit (pair y a ∈ L) = 1 := by
  classical
  have pa : 0<a := by omega
  have ne : ¬(2*a ∣ x) := Nat.not_dvd_of_pos_of_lt px (by omega)
  by_cases left : pair x a ∈ L
  · have right : pair y a ∉ L := fun h =>
      ne (PairWindow.reflect law pa px py left h (by rw [sum]))
    simp [bit,left,right]
  have right : pair y a ∈ L := by
    by_contra no
    have u := (PairWindow.subtract law x a px pa).mpr left
    have v := (PairWindow.subtract law y a py pa).mpr no
    have h := PairWindow.reflect law pa (by omega) (by omega) u v
        (show 2*a ∣ x+a+(y+a) from ⟨2,by omega⟩)
    have : 2 ∣ x+a := dvd_trans (dvd_mul_right 2 a) h
    omega
  simp [bit,left,right]

private noncomputable def mark (L : Set Pos) (a i : ℕ) : ℕ :=
  bit (pair (2*(i+1)) a ∈ L)

theorem even_count (law : IsPSet L) (oa : a%2=1) :
    (∑ i ∈ Finset.range a, bit (pair (2*(i+1)) a ∈ L)) = (a+1)/2 := by
  have pa : 0<a := by omega
  let f := mark L a
  have h : (∑ i ∈ Finset.range (a-1), (f i + f (a-1-1-i))) = a-1 := by
    calc
      _ = ∑ _i ∈ Finset.range (a-1), (1:ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        exact reflected law oa (by omega : 0<2*(i+1))
          (by omega : 0<2*(a-1-1-i+1)) (by omega) (by omega)
      _ = a-1 := by simp
  rw [Finset.sum_add_distrib,Finset.sum_range_reflect f (a-1)] at h
  have final : f (a-1)=1 := by
    have ok : pair (a+a) a ∈ L := (PairWindow.subtract law a a pa pa).mpr
      (PairWindow.diag law a pa)
    unfold f mark
    rw [show 2*(a-1+1)=a+a by omega]
    simp [bit,ok]
  change (∑ i ∈ Finset.range a, f i) = (a+1)/2
  have e := Finset.sum_range_succ f (a-1)
  rw [Nat.sub_add_cancel pa,final] at e
  omega

private theorem rotate (f : ℕ → ℕ) (a : ℕ) (per : ∀ i, f (a+i)=f i) (u : ℕ) :
    (∑ i ∈ Finset.range a, f (u+i)) = ∑ i ∈ Finset.range a, f i := by
  have A := Finset.sum_range_add f u a
  have B := Finset.sum_range_add f a u
  rw [Nat.add_comm a u] at B
  simp_rw [per] at B
  omega

theorem progressed_count (law : IsPSet L) (oa : a%2=1) (py : 0<y) (ey : y%2=0) :
    (∑ i ∈ Finset.range a, bit (pair (y+2*(3*a+1)*i) a ∈ L)) = (a+1)/2 := by
  obtain ⟨u,h⟩ : ∃ u, y=2*(u+1) := ⟨y/2-1,by omega⟩
  have pa : 0<a := by omega
  have per (i : ℕ) : mark L a (a+i) = mark L a i := by
    unfold mark
    have e := PairWindow.shift_pair law pa (by omega : 0<2*(i+1)) 1
    rw [show 2*(i+1)+2*a*1=2*(a+i+1) by omega] at e
    exact congrArg bit (propext e)
  calc
    _ = ∑ i ∈ Finset.range a, mark L a (u+i) := by
      apply Finset.sum_congr rfl
      intro i _
      have e := PairWindow.shift_pair law pa (by omega : 0<2*(u+i+1)) (3*i)
      rw [show y+2*(3*a+1)*i=2*(u+i+1)+2*a*(3*i) by rw [h]; ring]
      exact congrArg bit (propext e)
    _ = ∑ i ∈ Finset.range a, mark L a i := rotate _ _ per u
    _ = (a+1)/2 := even_count law oa

theorem splitPairs (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range (2*n), f i) =
      ∑ j ∈ Finset.range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,
      Finset.sum_range_succ f, Finset.sum_range_succ f, ih,
      Finset.sum_range_succ _ n,Nat.add_assoc]

#print axioms even_count
#print axioms progressed_count
end BCert.OddFamily
