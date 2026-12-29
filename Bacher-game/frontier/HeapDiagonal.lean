import HeapRelay

namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

/-- The four-row induction has one unconditional seed, H₃(4). -/
theorem steady (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) :
    H L (i-1) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases lo : i=4
    · subst i
      exact (tiny law).2
    have ge : 4 ≤ i-4 := by omega
    have div : (i-4)%4=0 := by omega
    have p := (relay law ge div (ih (i-4) (by omega) ge div)).2
    rwa [show i-4+3=i-1 by omega,show i-4+4=i by omega] at p

theorem diagonal (law : IsPSet L) (hi : 2 ≤ i) :
    E L i i ↔ i%4=3 := by
  rw [cornerE law hi]
  constructor
  · rintro ⟨odd,n⟩
    by_contra bad
    have a := (front law (by omega : 4 ≤ i-1) (by omega)
      (steady law (by omega) (by omega))).2.1
    rw [Nat.sub_add_cancel (by omega)] at a
    exact n a
  intro m
  refine ⟨by omega,?_⟩
  by_cases tiny : i=3
  · subst i
    exact fun h => ((edgeE law (by decide : 2 ≤ 2) (by decide : 2 < 3)).mp h).1
      ((first law (by decide : 2 ≤ 3)).1.mpr (by decide))
  have ge : 4 ≤ i-3 := by omega
  have p := (cross law ge (by omega) (steady law ge (by omega))).1
  rwa [show i-3+2=i-1 by omega,show i-3+3=i by omega] at p

/-- A statement in the original multiset game, with no table or row hypotheses. -/
theorem equal_even (law : IsPSet L) (hx : 4 ≤ x) (ev : x%2=0) :
    x ::ₘ x ::ₘ 2 ::ₘ 1 ::ₘ 0 ∈ L ↔ x%8=6 := by
  have h := diagonal law (by omega : 2 ≤ x/2)
  unfold E P at h
  rw [show 2*(x/2)=x by omega] at h
  rw [h]
  omega

theorem table (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) :
    H L (i-1) i ∧ D L i i ∧ E L i (i+1) ∧ H L (i+1) (i+1) ∧
    (D L i (i+2) ↔ H L (i-1) (i+2)) ∧ (E L i (i+3) ↔ D L i (i+2)) ∧
    (H L (i+2) (i+2) ↔ D L i (i+2)) ∧ ¬D L (i+2) (i+2) ∧
    (D L (i+2) (i+3) ↔ D L i (i+2)) ∧
    (E L (i+2) (i+4) ↔ D L i (i+2)) := by
  have hit := steady law hi m
  obtain ⟨a,b,c⟩ := front law hi m hit
  obtain ⟨_,d,e,_⟩ := shuttle law hi m hit
  exact ⟨hit,a,b,c,turn law hi m hit,hinge law hi m hit,d,e,
    (cross law hi m hit).2.2.1,(relay law hi m hit).1⟩

#print axioms steady
#print axioms diagonal
#print axioms equal_even
#print axioms table

end BCert.Row12.Triangle
