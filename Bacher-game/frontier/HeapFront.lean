import HeapSeeds

namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

theorem onH (law : IsPSet L) (hi : 2 ≤ i) :
    H L i i ↔ ¬D L (i-1) i ∧ ¬H L (i-1) i ∧ ¬E L i i := by
  rw [bandH law hi le_rfl (by omega),and_iff_right (beforeH law
    (by omega : 0 < i) (by omega : i-1 < i))]

/-- One mixed entry fixes the next two diagonal cells and their bridge. -/
theorem front (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) (hit : H L (i-1) i) :
    D L i i ∧ E L i (i+1) ∧ H L (i+1) (i+1) := by
  have nd := fun (d : D L (i-1) i) => ((edgeD law (i:=(i-1)) (j:=i) (by omega) (by omega)).mp d).2.2.1 hit
  have nh := fun (h : H L i i) => ((onH law (by omega : 2 ≤ i)).mp h).2.1 hit
  have ne := fun (e : E L i i) => (show i%2≠1 by omega) (((cornerE law (by omega : 2 ≤ i)).mp e).1)
  have dx := (cornerD law (by omega : 2 ≤ i)).mpr ⟨nd,nh⟩
  have ex : E L i (i+1) := by
    apply (edgeE law (i:=i) (j:=(i+1)) (by omega) (by omega)).mpr
    refine ⟨fun e => ((edgeE law (i:=(i-1)) (j:=(i+1)) (by omega) (by omega)).mp e).2.2.2 hit,ne,?_,nh⟩
    rw [show i+1-i=1 by omega,(first law (by omega : 2 ≤ i)).1]
    omega
  refine ⟨dx,ex,(onH law (by omega : 2 ≤ i+1)).mpr ⟨?_,?_,?_⟩⟩
  · exact fun d => ((edgeD law (i:=i) (j:=(i+1)) (by omega) (by omega)).mp d).2.1 dx
  · exact fun h => ((edgeH law (i:=i) (j:=(i+1)) (by omega) (by omega)).mp h).2.2.2.2 ex
  exact fun e => ((cornerE law (by omega : 2 ≤ i+1)).mp e).2 ex

theorem turn (law : IsPSet L) (hi : 4 ≤ i) (m : i%4=0) (hit : H L (i-1) i) :
    D L i (i+2) ↔ H L (i-1) (i+2) := by
  have a := front law hi m hit
  have nh : ¬H L i (i+1) := fun h => ((edgeH law (i:=i) (j:=(i+1)) (by omega) (by omega)).mp h).2.2.2.2 a.2.1
  have ne : ¬E L i (i+2) := fun e => ((edgeE law (i:=i) (j:=(i+2)) (by omega) (by omega)).mp e).2.1 a.2.1
  constructor
  · intro d
    have r := (edgeD law (i:=i) (j:=(i+2)) (by omega) (by omega)).mp d
    by_contra h
    exact r.2.2.1 ((bandH law (i:=i) (j:=(i+2)) (by omega) (by omega) (by omega)).mpr ⟨r.1,h,nh,ne⟩)
  intro h
  refine (edgeD law (i:=i) (j:=(i+2)) (by omega) (by omega)).mpr ⟨fun d => ((edgeD law (i:=(i-1)) (j:=(i+2)) (by omega) (by omega)).mp d).2.2.1 h,fun d => ((edgeD law (i:=i) (j:=(i+1)) (by omega) (by omega)).mp d).2.1 a.1,
    fun t => ((edgeH law (i:=i) (j:=(i+2)) (by omega) (by omega)).mp t).2.2.1 h,?_⟩
  rw [show i+2-i=2 by omega,(second law hi).2]
  omega

#print axioms onH
#print axioms front
#print axioms turn

end BCert.Row12.Triangle
