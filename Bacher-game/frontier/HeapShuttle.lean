import HeapHinge

namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

/-- Propagate the remaining free bit along the next row. -/
theorem shuttle (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) (hit : H L (i-1) i) :
    (D L (i+1) (i+2) ↔ ¬D L i (i+2)) ∧
    (H L (i+2) (i+2) ↔ D L i (i+2)) ∧ ¬D L (i+2) (i+2) ∧
    (E L (i+1) (i+3) ↔ ¬D L i (i+2)) ∧
    (H L (i+1) (i+3) ↔ D L i (i+2)) ∧ ¬D L (i+1) (i+3) := by
  have a := (front law hi m hit).2.2
  have e : ¬E L (i+1) (i+2) := fun h => ((edgeE law (i:=(i+1)) (j:=(i+2)) (by omega) (by omega)).mp h).2.2.2 a
  have h : ¬H L (i+1) (i+2) := fun r => ((edgeH law (i:=(i+1)) (j:=(i+2)) (by omega) (by omega)).mp r).2.2.2.1 a
  have d : ¬D L (i+1) (i+1) := fun r => ((cornerD law (by omega : 2 ≤ i+1)).mp r).2 a
  have du : D L (i+1) (i+2) ↔ ¬D L i (i+2) := by
    refine ⟨fun r => ((edgeD law (i:=(i+1)) (j:=(i+2)) (by omega) (by omega)).mp r).1,fun r => (edgeD law (i:=(i+1)) (j:=(i+2)) (by omega) (by omega)).mpr ⟨r,d,h,?_⟩⟩
    rw [show i+2-(i+1)=1 by omega]
    exact (first law (by omega)).2.2
  have z : ¬E L (i+2) (i+2) := fun r =>
    (show (i+2)%2≠1 by omega) ((cornerE law (by omega : 2 ≤ i+2)).mp r).1
  have hu : H L (i+2) (i+2) ↔ D L i (i+2) := by
    rw [onH law (by omega),show i+2-1=i+1 by omega,du,not_not,and_iff_left ⟨h,z⟩]
  have dd : ¬D L (i+2) (i+2) := by
    intro r
    have t := (cornerD law (by omega : 2 ≤ i+2)).mp r
    exact t.1 (du.mpr (fun g => t.2 (hu.mpr g)))
  have eu : E L (i+1) (i+3) ↔ ¬D L i (i+2) := by
    rw [(edgeE law (i:=(i+1)) (j:=(i+3)) (by omega) (by omega)),show i+1-1=i by omega,hinge law hi m hit,and_iff_left]
    refine ⟨e,?_,h⟩
    rw [show i+3-(i+1)=2 by omega,(second law (by omega : 4 ≤ i+1)).1]
    omega
  have hv : H L (i+1) (i+3) ↔ D L i (i+2) := by
    constructor
    · intro r
      exact Classical.byContradiction fun u => ((edgeH law (i:=(i+1)) (j:=(i+3)) (by omega) (by omega)).mp r).2.2.2.2 (eu.mpr u)
    intro r
    refine (bandH law (i:=(i+1)) (j:=(i+3)) (by omega) (by omega) (by omega)).mpr ⟨fun b => ((edgeD law (i:=i) (j:=(i+3)) (by omega) (by omega)).mp b).2.1 r,?_,h,fun b => eu.mp b r⟩
    exact fun b => ((edgeH law (i:=i) (j:=(i+3)) (by omega) (by omega)).mp b).2.2.2.2 ((hinge law hi m hit).mpr r)
  refine ⟨du,hu,dd,eu,hv,?_⟩
  intro t
  have b := (edgeD law (i:=(i+1)) (j:=(i+3)) (by omega) (by omega)).mp t
  exact b.2.1 (du.mpr (fun c => b.2.2.1 (hv.mpr c)))

#print axioms shuttle

end BCert.Row12.Triangle
