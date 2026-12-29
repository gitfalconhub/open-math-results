import ClassDiscount

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Pick a descendant maximizing an integer density level. At that
descendant and every further refinement the next level is an upper bound. -/

variable {bad : Cell → Prop} {c : Cell} {m N : ℕ}

theorem peak (large : ¬capped bad c N m) :
    ∃ u t, c.below u ∧ m≤t ∧ ¬capped bad u N t ∧
      ∀ v, u.below v → capped bad v N (t+1) := by
  let P (i : ℕ) := ∃ u, c.below u ∧ ¬capped bad u N i
  have a : P m := ⟨c,c.refl,large⟩
  have b : m≤N := by
    apply byContradiction
    intro h
    exact large (raise_limit (whole bad c N) (by omega))
  let t := Nat.findGreatest P N
  obtain ⟨u,e,y⟩ := Nat.findGreatest_spec b a
  refine ⟨u,t,e,Nat.le_findGreatest b a,y,?_⟩
  intro v g
  by_cases z : t+1≤N
  · apply byContradiction
    intro n
    exact Nat.findGreatest_is_greatest (P:=P) (Nat.lt_succ_self t) z
      ⟨v,Cell.trans e g,n⟩
  exact raise_limit (whole bad v N) (by omega)

theorem many {B t : ℕ} (h : ¬capped bad c (m*B) t) (hm : m≤t) :
    ∃ d, 0<d ∧ d ≤ B*count bad c d := by
  apply byContradiction
  intro f
  apply h
  refine ⟨1,by omega,?_⟩
  intro d hd _
  have g : B * count bad c d ≤ d := by
    by_cases v : d ≤ B*count bad c d
    · exact False.elim (f ⟨d,hd,v⟩)
    omega
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ g).trans (Nat.mul_le_mul_right _ hm)

#print axioms peak
#print axioms many
end
end BCert.Cylinder
