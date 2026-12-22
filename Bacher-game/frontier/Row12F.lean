import Row12Defs
import Anchor
import BacherTriple

/- Two fixed ones in Bacher's game. The mixed case is the two-ones instance
   of Ho2ru's rule (C), Left to Solve note 2625693 on MO 401753.
   The three-heap classification is the anchored rule from UlteriorAI's R1. -/
namespace BCert.Row12
open Multiset
variable {L : Set Pos} {o e x y : ℕ}

theorem swapF (L : Set Pos) (x y : ℕ) : F L x y ↔ F L y x := by
  unfold F
  rw [cons_swap y x]

private theorem below (law : IsPSet L) (he : e%2=0) (ho : o%2=1) (lt : o<e) :
    F L o e := by
  apply Anchor.largest_even law (s:=o ::ₘ 1 ::ₘ 1 ::ₘ 0) _ he
  · simp [lt,show 1<e by omega]
  · simp [Anchor.Core,ho]

private theorem two_even (law : IsPSet L) (px : 0<x) (ex : x%2=0) (ey : y%2=0)
    (le : x≤y) : ¬F L y x := by
  have big : 1<x := by omega
  have move : Move (x ::ₘ y ::ₘ 1 ::ₘ 1 ::ₘ 0) ((x-1) ::ₘ y ::ₘ 1 ::ₘ 1 ::ₘ 0) :=
    ⟨x,1,cons_le_cons x (singleton_le.mpr (by simp)),by decide,big.le,
      by rw [if_neg big.ne',erase_cons_head]⟩
  intro yes
  exact (law _).mp yes _ move
    ((swapF L (x-1) y).mp (below law ey (by omega) (by omega)))

theorem same (law : IsPSet L) (px : 0<x) (py : 0<y) (h : x%2=y%2) : ¬F L x y := by
  by_cases odd : x%2=1
  · intro yes
    have bad := (Anchor.odd_iff law (s:=y ::ₘ x ::ₘ 1 ::ₘ 1 ::ₘ 0) (by simp)
      (by simp [odd,show y%2=1 by omega])).mp yes
    simp at bad
  rcases le_total y x with le|le
  · exact two_even law py (by omega) (by omega) le
  · exact fun yes => two_even law px (by omega) (by omega) le ((swapF L x y).mp yes)

private theorem inside (big : 1<e) {q : List ℕ} (hq : q ∈ children [e,1,1]) :
    (↑q : Pos) = e ::ₘ 1 ::ₘ 0 ∨ (↑q : Pos) = (e-1) ::ₘ 1 ::ₘ 1 ::ₘ 0 := by
  have p : 0<e := by omega
  have m := (move_iff [e,1,1] (by simp [p]) (↑q)).mpr ⟨q,hq,rfl⟩
  rcases (large_moves e [1,1] (by simp) (by simp [big]) p _).mp m with
    ⟨v,hv,E⟩|⟨a,ha,E⟩
  · change v ∈ [[1]] at hv
    have ev := List.mem_singleton.mp hv
    subst v
    exact Or.inl E.symm
  · have eq : a=1 := by simpa using ha
    subst a
    exact Or.inr E.symm

private theorem toggle (law : IsPSet L) (pe : 0<e) (he : e%2=0) (ho : o%2=1)
    (lt : e<o) : F L e o ↔ ¬F L e (o-e) := by
  have po : 0<o := by omega
  have big : 1<e := by omega
  have moves := large_moves o [e,1,1] (by simp [pe]) (by simp [lt,show 1<o by omega]) po
  constructor
  · intro yes
    exact (law _).mp yes _ ((moves _).mpr (Or.inr ⟨e,by simp,rfl⟩))
  intro no
  apply (law _).mpr
  intro t mt
  rcases (moves t).mp mt with ⟨q,hq,rfl⟩|⟨a,ha,rfl⟩
  · change o ::ₘ (↑q : Pos) ∉ L
    rcases inside big hq with h|h
    · rw [h,cons_swap e 1,cons_swap o 1]
      change BacherTriple.tri 1 o e ∉ L
      rw [BacherTriple.triple_outcome law po pe]
      omega
    · rw [h]
      exact same (x:=e-1) (y:=o) law (by omega) po (by omega)
  · have either : a=e ∨ a=1 := by simpa using ha
    rcases either with rfl|rfl
    · exact no
    · exact same (x:=e) (y:=o-1) law pe (by omega) (by omega)

theorem mixed (law : IsPSet L) (pe : 0<e) (he : e%2=0) (ho : o%2=1) :
    F L e o ↔ (o/e)%2=0 := by
  induction o using Nat.strong_induction_on with
  | h o ih =>
    by_cases lt : o<e
    · rw [Nat.div_eq_of_lt lt]
      exact iff_of_true ((swapF L o e).mp (below law he ho lt)) rfl
    have gt : e<o := by omega
    have eq : o/e = (o-e)/e+1 := by
      calc
        o/e = (o-e+e)/e := by rw [Nat.sub_add_cancel gt.le]
        _ = (o-e)/e+1 := Nat.add_div_right _ pe
    rw [toggle law pe he ho gt,ih (o-e) (by omega) (by omega),eq]
    omega

#print axioms same
#print axioms mixed
#print axioms swapF
end BCert.Row12
