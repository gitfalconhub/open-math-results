import JointLimit

namespace BCert.Residues
open Multiset
variable {ξ : Residues} {A : Finset ℕ} {x y : ℕ}

/-- Single-vertex test for a seed. C is allowed to be empty, so the
    unanchored pair of new heaps is tested as well. -/
def Vertex (ξ : Residues) (A : Finset ℕ) (x : ℕ) : Prop :=
  A.sup id < x ∧ Good (insert x (A : Set ℕ)) ∧
  ∀ L : Set Pos, IsPSet L → ∀ c ∈ A.powerset, Near ξ (fun y => y ::ₘ x ::ₘ c.val ∈ L)

theorem vertex_of_joint (bx : A.sup id < x) (near : Near ξ (Joint A x)) : Vertex ξ A x := by
  refine ⟨bx,?_,?_⟩
  · obtain ⟨y,_,_,h⟩ := near 1 (by decide) 0
    exact fun L law U hu su => h L law U hu (su.trans (Set.subset_insert y _))
  intro L law c hc m pm B
  have ca := Finset.mem_powerset.mp hc
  obtain ⟨y,by',r,G⟩ := near m pm (x+B)
  refine ⟨y,by omega,r,?_⟩
  have less (z : ℕ) (hz : z∈c) : z<x :=
    lt_of_le_of_lt (Finset.le_sup (f:=id) (ca hz)) bx
  have fx : x∉c := fun h => (less x h).false
  have fy : y∉insert x c := by
    intro h
    rcases Finset.mem_insert.mp h with e|e
    · omega
    have := less _ e
    omega
  change y ::ₘ x ::ₘ c.val ∈ L
  rw [←Finset.insert_val_of_notMem fx,←Finset.insert_val_of_notMem fy]
  apply G L law _ (by simp)
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|h
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  rcases Finset.mem_insert.mp h with rfl|h
  · exact Set.mem_insert _ _
  exact Set.mem_insert_of_mem _ (ca h)

private theorem assemble {L : Set Pos} (law : IsPSet L) (ne : x≠y)
    (gx : Good (insert x (A : Set ℕ))) (gy : Good (insert y (A : Set ℕ)))
    (both : ∀ c ∈ A.powerset, y ::ₘ x ::ₘ c.val ∈ L) : Joint A x y := by
  intro L' law' U hn hu
  by_cases cy : y∈U
  · by_cases cx : x∈U
    · let c := (U.erase y).erase x
      have star : c ∈ A.powerset := by
        apply Finset.mem_powerset.mpr
        intro z hz
        obtain ⟨zx,h⟩ := Finset.mem_erase.mp hz
        obtain ⟨zy,u⟩ := Finset.mem_erase.mp h
        exact ((hu u).resolve_left zy).resolve_left zx
      have eq : y ::ₘ x ::ₘ c.val = U.val := by
        have hx := Finset.mem_erase.mpr ⟨ne,cx⟩
        unfold c
        rw [←Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
          Finset.insert_erase hx,←Finset.insert_val_of_notMem (Finset.notMem_erase _ _),
          Finset.insert_erase cy]
      have p := both c star
      rw [eq] at p
      exact (same_outcome law law' _).mp p
    apply gy L' law' U hn
    intro z hz
    rcases hu hz with rfl|rfl|h
    · exact Set.mem_insert _ _
    · contradiction
    exact Set.mem_insert_of_mem _ h
  apply gx L' law' U hn
  intro z hz
  exact (hu hz).resolve_left (by intro e;exact cy (e ▸ hz))

private theorem simultaneous {L : Set Pos} (law : IsPSet L)
    (pos : ∀ a ∈ A, 0<a) (v : Vertex ξ A x) :
    Stable ξ (fun y => ∀ c ∈ A.powerset, y ::ₘ x ::ₘ c.val ∈ L) := by
  apply stable_finset
  intro c hc
  have pp : ∀ a ∈ x::c.toList, 0<a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|h
    · exact lt_of_le_of_lt (Nat.zero_le _) v.1
    exact pos a (Finset.mem_powerset.mp hc (Finset.mem_toList.mp h))
  have per : EventuallyPeriodic (fun y => y ::ₘ x ::ₘ c.val ∈ L) := by
    have row := row_periodic law (x::c.toList) pp
    change EventuallyPeriodic (fun y => y ::ₘ x ::ₘ (↑c.toList : Pos) ∈ L) at row
    simpa only [Finset.toList,Multiset.coe_toList] using row
  exact stable_of_periodic per (v.2.2 L law c hc)

/-- Eliminate another near-quantifier in favor of the explicit tests
    with each fixed core of the seed. No test involving three new members
    is asserted here. -/
theorem joint_core_iff (ξ : Residues) (A : Finset ℕ) (pos : ∀ a ∈ A, 0<a) :
    Near ξ (fun x => Near ξ (Joint A x)) ↔ Near ξ (Vertex ξ A) := by
  constructor
  · intro h m pm B
    obtain ⟨x,l,r,v⟩ := h m pm (B+A.sup id)
    exact ⟨x,by omega,r,vertex_of_joint (by omega) v⟩
  intro h m pm B
  obtain ⟨x,l,r,v⟩ := h m pm B
  refine ⟨x,l,r,fun d pd C => ?_⟩
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨q,N,pq,F⟩ := simultaneous law pos v
  have D := Nat.mul_pos pd pq
  obtain ⟨y,g,s,w⟩ := h (d*q) D (x+C+N)
  exact ⟨y,by omega,restrict s pd D (dvd_mul_right _ _),
    assemble law (by omega) v.2.1 w.2.1
      (F _ (by omega) (restrict s pq D (dvd_mul_left _ _)))⟩

#print axioms vertex_of_joint
#print axioms joint_core_iff
end BCert.Residues
