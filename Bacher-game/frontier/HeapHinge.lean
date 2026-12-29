import HeapFront

namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

theorem hinge (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) (hit : H L (i-1) i) :
    E L i (i+3) ↔ D L i (i+2) := by
  by_cases small : i=4
  · subst i
    rw [turn law hi m hit]
    exact iff_of_false (fourth law (by decide) (by decide)) (third law (by decide : 6 ≤ 6)).2.2
  have hi8 : 8 ≤ i := by omega
  have t := third law (by omega : 6 ≤ i-1)
  have a := front law hi m hit
  have n2 : ¬E L (i-1) (i+2) := by
    intro h
    have l := ((edgeE law (i:=(i-1)) (j:=(i+2)) (by omega) (by omega)).mp h).2.2.1
    rw [show i+2-(i-1)=3 by omega] at l
    exact l (t.1.mpr (by omega))
  rw [turn law hi m hit]
  constructor
  · intro yes
    by_contra h
    have b := (edgeE law (i:=i) (j:=(i+3)) (by omega) (by omega)).mp yes
    have d : D L (i-1) (i+2) := by
      by_contra no
      have c := (turn law hi m hit).mp
      apply h
      apply c
      refine (edgeD law (i:=i) (j:=(i+2)) (by omega) (by omega)).mpr ⟨no,fun d => ((edgeD law (i:=i) (j:=(i+1)) (by omega) (by omega)).mp d).2.1 a.1,b.2.2.2,?_⟩
      rw [show i+2-i=2 by omega,(second law hi).2]
      omega
    have e : E L (i-2) (i+3) := by
      by_contra no
      apply b.1
      refine (edgeE law (i:=(i-1)) (j:=(i+3)) (by omega) (by omega)).mpr ⟨no,n2,?_,h⟩
      rw [show i+3-(i-1)=4 by omega]
      exact fourth law (by omega) (by omega)
    have r := (edgeD law (i:=(i-1)) (j:=(i+2)) (by omega) (by omega)).mp d
    have v : ¬H L (i-2) (i+2) := ((edgeE law (i:=(i-2)) (j:=(i+3)) (by omega) (by omega)).mp e).2.2.2
    exact h ((bandH law (i:=(i-1)) (j:=(i+2)) (by omega) (by omega) (by omega)).mpr ⟨r.1,v,fun u => ((edgeH law (i:=(i-1)) (j:=(i+1)) (by omega) (by omega)).mp u).2.2.2.1 hit,n2⟩)
  intro h
  have d := (turn law hi m hit).mpr h
  refine (edgeE law (i:=i) (j:=(i+3)) (by omega) (by omega)).mpr ⟨fun e => ((edgeE law (i:=(i-1)) (j:=(i+3)) (by omega) (by omega)).mp e).2.2.2 h,
    fun e => ((edgeE law (i:=i) (j:=(i+2)) (by omega) (by omega)).mp e).2.1 a.2.1,?_,((edgeD law (i:=i) (j:=(i+2)) (by omega) (by omega)).mp d).2.2.1⟩
  rw [show i+3-i=3 by omega,(third law (by omega : 6 ≤ i)).1]
  omega

#print axioms hinge

end BCert.Row12.Triangle
