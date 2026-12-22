import JointFour

namespace BCert.Residues
open Multiset PairWindow
variable {r : ℕ}

def FourClass (r : ℕ) : Set ℕ := {b | 4 < b ∧ b%8=r}

def FourReturns (r : ℕ) : Set ℕ := {b | b∈FourClass r ∧ ReturnFour b}

/-- The one-anchor question with a specified odd residue reduces to an
    ordinary pair clique on an explicit set of returning vertices. Neither
    side requires any triple made solely of the new members. -/
theorem four_clique_iff (odd : r=1 ∨ r=3) :
    (∃ T : Set ℕ, T.Infinite ∧ T ⊆ FourClass r ∧
      ∀ x ∈ T, ∀ y ∈ T, x≠y → Joint {4} x y) ↔
    (∃ T : Set ℕ, T.Infinite ∧ T ⊆ FourReturns r ∧
      ∀ x ∈ T, ∀ y ∈ T, x≠y → ∀ L : Set BCert.Pos, BCert.IsPSet L → pair x y ∈ L) := by
  constructor
  · rintro ⟨T,inf,sub,G⟩
    obtain ⟨ξ,h⟩ := extract inf
    obtain ⟨z,_,e,hz⟩ := h 8 (by decide) 0
    unfold Nat.ModEq at e
    rw [Nat.mod_eq_of_lt (ξ.small 8 (by decide))] at e
    have lim : ξ.val 8=r := e.symm.trans (sub hz).2
    refine ⟨T,inf,?_,?_⟩
    · intro x hx
      obtain ⟨big,ex⟩ := sub hx
      have near : Near ξ (Joint {4} x) := by
        intro m pm B
        obtain ⟨y,by',s,hy⟩ := h m pm (x+B)
        exact ⟨y,by omega,s,G x hx y hy (by omega)⟩
      have v := vertex_of_joint (A:={4}) (x:=x) (by simpa using big) near
      exact ⟨sub hx,((vertex_four_iff big (by omega) (by omega : x%8=ξ.val 8)).mp v).2⟩
    intro x hx y hy ne L law
    have g := G x hx y hy ne L law {x,y} (by simp) (by
      intro a ha
      change a ∈ ({x,y} : Finset ℕ) at ha
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl <;> simp)
    rw [Finset.insert_val_of_notMem (by simpa using ne),Finset.singleton_val] at g
    exact g
  rintro ⟨T,inf,sub,G⟩
  obtain ⟨ξ,h⟩ := extract inf
  obtain ⟨z,_,e,hz⟩ := h 8 (by decide) 0
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt (ξ.small 8 (by decide))] at e
  have lim : ξ.val 8=r := e.symm.trans (sub hz).1.2
  have hit : Near ξ (fun b => b%8=ξ.val 8 ∧ PairHit ξ b ∧ ReturnFour b) := by
    intro m pm B
    obtain ⟨b,gt,rho,hb⟩ := h m pm B
    obtain ⟨⟨big,eb⟩,ret⟩ := sub hb
    refine ⟨b,gt,rho,by omega,?_,ret⟩
    intro L law
    obtain ⟨y,by',s,hy⟩ := h (2*b) (by omega) b
    exact (pair_test law (by omega : 0<b) (by omega : 0<y) s).mp
      (G b hb y hy (by omega) L law)
  obtain ⟨f,inc,big,limit,P⟩ := (joint_four_iff ξ (by omega)).mpr hit
  obtain ⟨N,g⟩ := limit 8 (by decide)
  let u := fun i => f (N+i)
  have mono : StrictMono u := fun _ _ lt => inc (Nat.add_lt_add_left lt N)
  refine ⟨Set.range u,Set.infinite_range_of_injective mono.injective,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    have v := g (N+i) (by omega)
    unfold Nat.ModEq at v
    rw [Nat.mod_eq_of_lt (ξ.small 8 (by decide))] at v
    exact ⟨big _,v.trans lim⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  rcases lt_or_gt_of_ne (show i≠j from fun e => ne (congrArg u e)) with l | l
  · exact P _ _ (Nat.add_lt_add_left l N)
  exact (P _ _ (Nat.add_lt_add_left l N)).swap

#print axioms four_clique_iff
end BCert.Residues
