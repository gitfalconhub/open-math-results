import HeapShuttle

namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

/-- The free bit cancels in the next ordinary cell and its two neighbours
again encode it. In particular the last odd diagonal is forced. -/
theorem cross (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) (hit : H L (i-1) i) :
    ¬E L (i+2) (i+3) ∧ (H L (i+2) (i+3) ↔ ¬D L i (i+2)) ∧
    (D L (i+2) (i+3) ↔ D L i (i+2)) ∧ E L (i+3) (i+3) := by
  obtain ⟨_,h0,d0,e1,h1,d1⟩ := shuttle law hi m hit
  have e2 : ¬E L (i+2) (i+3) := by
    intro r
    have b := (edgeE law (i:=(i+2)) (j:=(i+3)) (by omega) (by omega)).mp r
    exact b.1 (e1.mpr (fun q => b.2.2.2 (h0.mpr q)))
  have h2 : H L (i+2) (i+3) ↔ ¬D L i (i+2) :=
    ⟨fun h q => ((edgeH law (i:=(i+2)) (j:=(i+3)) (by omega) (by omega)).mp h).2.2.1 (h1.mpr q),fun n =>
      (bandH law (i:=(i+2)) (j:=(i+3)) (by omega) (by omega) (by omega)).mpr ⟨d1,fun x => n (h1.mp x),fun x => n (h0.mp x),e2⟩⟩
  have d2 : D L (i+2) (i+3) ↔ D L i (i+2) := by
    refine ⟨fun t => Classical.byContradiction fun c =>
      ((edgeD law (i:=(i+2)) (j:=(i+3)) (by omega) (by omega)).mp t).2.2.1 (h2.mpr c),fun q => (edgeD law (i:=(i+2)) (j:=(i+3)) (by omega) (by omega)).mpr ⟨d1,d0,fun r => h2.mp r q,?_⟩⟩
    rw [show i+3-(i+2)=1 by omega]
    exact (first law (by omega)).2.2
  exact ⟨e2,h2,d2,(cornerE law (by omega : 2 ≤ i+3)).mpr ⟨by omega,e2⟩⟩

theorem relay (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) (hit : H L (i-1) i) :
    (E L (i+2) (i+4) ↔ D L i (i+2)) ∧ H L (i+3) (i+4) := by
  obtain ⟨_,_,_,e1,h1,_⟩ := shuttle law hi m hit
  obtain ⟨e2,h2,_,e3⟩ := cross law hi m hit
  have u : ¬E L (i+1) (i+4) := by
    intro r
    have b := (edgeE law (i:=(i+1)) (j:=(i+4)) (by omega) (by omega)).mp r
    exact b.2.1 (e1.mpr (fun q => b.2.2.2 (h1.mpr q)))
  have v : E L (i+2) (i+4) ↔ D L i (i+2) := by
    refine ⟨fun h => Classical.byContradiction fun q => ((edgeE law (i:=(i+2)) (j:=(i+4)) (by omega) (by omega)).mp h).2.2.2 (h2.mpr q),
      fun q => (edgeE law (i:=(i+2)) (j:=(i+4)) (by omega) (by omega)).mpr ⟨u,e2,?_,fun t => h2.mp t q⟩⟩
    rw [show i+4-(i+2)=2 by omega,(second law (by omega : 4 ≤ i+2)).1]
    omega
  refine ⟨v,(bandH law (i:=(i+3)) (j:=(i+4)) (by omega) (by omega) (by omega)).mpr ⟨?_,?_,fun h => ((edgeH law (i:=(i+3)) (j:=(i+3)) (by omega) (by omega)).mp h).2.2.2.2 e3,?_⟩⟩
  · intro t
    have b := ((edgeD law (i:=(i+2)) (j:=(i+4)) (by omega) (by omega)).mp t).2.2.2
    rw [show i+4-(i+2)=2 by omega,(second law (by omega : 4 ≤ i+2)).2] at b
    omega
  · intro t
    have b := (edgeH law (i:=(i+2)) (j:=(i+4)) (by omega) (by omega)).mp t
    exact b.2.2.2.1 (h2.mpr (fun q => b.2.2.2.2 (v.mpr q)))
  intro r
  have b := ((edgeE law (i:=(i+3)) (j:=(i+4)) (by omega) (by omega)).mp r).2.2.1
  rw [show i+4-(i+3)=1 by omega,(first law (by omega : 2 ≤ i+3)).1] at b
  omega

#print axioms cross
#print axioms relay

end BCert.Row12.Triangle
