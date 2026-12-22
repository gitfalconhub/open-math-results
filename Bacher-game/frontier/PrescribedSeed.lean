import SeededLimit

namespace BCert.Residues
variable {ξ : Residues} {S T : Set ℕ} {K : ℕ → Prop} {A : Finset ℕ}

private theorem subset_good (good : GoodAt K T) (inc : S ⊆ T) : GoodAt K S := by
  intro L law U nonempty sub size
  exact good L law U nonempty (sub.trans inc) size

theorem near_infinite (near : Near ξ (fun x => x ∈ S)) : S.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨x,lt,_,hx⟩ := near 1 (by decide) B
  exact ⟨x,hx,lt⟩

/-- Inside the same reservoir and near the same phase, a finite subset
    can be retained exactly when it already passes the requested tests. -/
theorem preserve_iff (inc : (A : Set ℕ) ⊆ S) (pos : ∀ x ∈ S, 0<x)
    (near : Near ξ (fun x => x ∈ S)) (tail : TailAt ξ K S) :
    (∃ T : Set ℕ, (A : Set ℕ) ⊆ T ∧ T ⊆ S ∧ Near ξ (fun x => x ∈ T) ∧ GoodAt K T) ↔
      GoodAt K (A : Set ℕ) := by
  constructor
  · rintro ⟨T,sub,_,_,good⟩
    exact subset_good good sub
  intro base
  obtain ⟨f,mono,inside,large,lim,G⟩ := thin_with_seed inc base pos near tail
  refine ⟨(A : Set ℕ) ∪ Set.range f,Set.subset_union_left,?_,?_,G⟩
  · rintro x (ax|⟨i,rfl⟩)
    · exact inc ax
    exact inside i
  intro m pm B
  obtain ⟨N,H⟩ := lim m pm
  have pf (i : ℕ) : 0<f i := lt_of_le_of_lt (Nat.zero_le _) (large i)
  exact ⟨f (N+B),lt_of_le_of_lt (Nat.le_add_left _ _) (strict_large mono pf _),
    H _ (Nat.le_add_right _ _),.inr ⟨_,rfl⟩⟩

theorem prescribed_phase_iff (A : Finset ℕ) (K : ℕ → Prop) (ξ : Residues) :
    (∃ T : Set ℕ, (A : Set ℕ) ⊆ T ∧ (∀ x ∈ T, 0<x) ∧
      Near ξ (fun x => x ∈ T) ∧ GoodAt K T) ↔
    GoodAt K (A : Set ℕ) ∧ ∃ S : Set ℕ, (A : Set ℕ) ⊆ S ∧
      (∀ x ∈ S, 0<x) ∧ Near ξ (fun x => x ∈ S) ∧ TailAt ξ K S := by
  constructor
  · rintro ⟨T,inc,pos,near,G⟩
    exact ⟨subset_good G inc,T,inc,pos,near,tail_of_near near G⟩
  rintro ⟨base,S,inc,pos,near,tail⟩
  obtain ⟨T,sub,ss,atT,G⟩ := (preserve_iff inc pos near tail).mpr base
  exact ⟨T,sub,fun x hx => pos x (ss hx),atT,G⟩

/-- Existence of an infinite extension of a prescribed finite seed for
    any collection of cardinalities. Positivity is required on both sides
    for the reservoir, so it also follows for the seed. -/
theorem prescribed_iff (A : Finset ℕ) (K : ℕ → Prop) :
    (∃ T : Set ℕ, (A : Set ℕ) ⊆ T ∧ T.Infinite ∧ (∀ x ∈ T, 0<x) ∧ GoodAt K T) ↔
    GoodAt K (A : Set ℕ) ∧ ∃ ξ : Residues, ∃ S : Set ℕ, (A : Set ℕ) ⊆ S ∧
      (∀ x ∈ S, 0<x) ∧ Near ξ (fun x => x ∈ S) ∧ TailAt ξ K S := by
  constructor
  · rintro ⟨T,sub,I,pos,G⟩
    obtain ⟨ξ,near⟩ := extract I
    exact ⟨subset_good G sub,ξ,T,sub,pos,near,tail_of_near near G⟩
  rintro ⟨base,ξ,H⟩
  obtain ⟨T,sub,pos,near,G⟩ := (prescribed_phase_iff A K ξ).mpr ⟨base,H⟩
  exact ⟨T,sub,near_infinite near,pos,G⟩

/-- Full game, including all nonempty subsets of the original finite seed. -/
theorem prescribed_bacher_iff (A : Finset ℕ) :
    (∃ T : Set ℕ, (A : Set ℕ) ⊆ T ∧ T.Infinite ∧ (∀ x ∈ T, 0<x) ∧ Good T) ↔
    Good (A : Set ℕ) ∧ ∃ ξ : Residues, ∃ S : Set ℕ, (A : Set ℕ) ⊆ S ∧
      (∀ x ∈ S, 0<x) ∧ Near ξ (fun x => x ∈ S) ∧ TailAt ξ (fun _ => True) S := by
  simpa [GoodAt,Good] using prescribed_iff A (fun _ => True)

#print axioms preserve_iff
#print axioms prescribed_phase_iff
#print axioms prescribed_iff
#print axioms prescribed_bacher_iff
end BCert.Residues
