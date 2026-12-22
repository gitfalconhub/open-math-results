import JointLogic

/- All positive good sets extending the anchor triple, including the
   anchor triple itself. Maximality is taken among all positive good sets. -/
namespace BCert.Seventy
variable {i j : ℕ} {S : Set ℕ}

def Family (S : Set ℕ) : Prop := Good S ∧ HasSeed S ∧ ∀ x ∈ S, 0 < x

private theorem pairListed (proof : Evidence) (f : Family S)
    (hi : i ∈ labels) (hj : j ∈ labels) (ij : i < j)
    (a : 48*i ∈ S) (b : 48*j ∈ S) :
    ∃ u ∈ catalog, S=(u : Set ℕ) := by
  have h := linked proof f.1 f.2.1 (label_iff.mp hi).1 ij (label_iff.mp hj).2 a b
  exact ⟨twoMore (i,j), Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(i,j),List.mem_toFinset.mpr h,rfl⟩)),full proof f.2.2 f.1 f.2.1 hi hj ij a b⟩

private theorem listed (proof : Evidence) (f : Family S) :
    ∃ u ∈ catalog, S=(u : Set ℕ) := by
  have sub : (anchors : Set ℕ) ⊆ S := by
    intro x m
    simp [anchors] at m
    rcases m with rfl|rfl|rfl
    · exact f.2.1.2.2
    · exact f.2.1.2.1
    exact f.2.1.1
  by_cases e : ∃ x ∈ S, x ∉ anchors
  · obtain ⟨x,hx,h⟩ := e
    obtain ⟨i,hi,rfl⟩ := extra f.1 f.2.1 (f.2.2 x hx) hx h
    by_cases e : ∃ y ∈ S, y ∉ oneMore i
    · obtain ⟨y,hy,k⟩ := e
      have m : y ∉ anchors := fun h => k (Finset.mem_insert_of_mem h)
      obtain ⟨j,hj,rfl⟩ := extra f.1 f.2.1 (f.2.2 y hy) hy m
      rcases lt_trichotomy i j with ij|eq|ji
      · exact pairListed proof f hi hj ij hx hy
      · subst j
        exact (k (Finset.mem_insert_self _ _)).elim
      exact pairListed proof f hj hi ji hy hx
    refine ⟨oneMore i,Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)),?_⟩
    apply Set.Subset.antisymm
    · exact fun y hy => Classical.byContradiction fun k => e ⟨y,hy,k⟩
    intro y m
    rcases Finset.mem_insert.mp m with rfl|k
    · exact hx
    exact sub k
  refine ⟨anchors,Finset.mem_insert_self _ _,Set.Subset.antisymm ?_ sub⟩
  exact fun x hx => Classical.byContradiction fun k => e ⟨x,hx,k⟩

private theorem realize (proof : Evidence) {u : Finset ℕ} (m : u ∈ catalog) :
    Family (u : Set ℕ) := by
  simp only [catalog,Finset.mem_insert,Finset.mem_union,Finset.mem_image,List.mem_toFinset] at m
  rcases m with rfl|⟨i,hi,rfl⟩|⟨⟨i,j⟩,p,rfl⟩
  · have eq : (anchors : Set ℕ) = members [24,4,3] := by ext; simp [anchors,members]
    refine ⟨by rw [eq];exact seed_good,?_,?_⟩
    · simp [HasSeed,anchors]
    simp [anchors]
  · obtain ⟨pi,mi⟩ := label_iff.mp hi
    have eq : (oneMore i : Set ℕ) = members [48*i,24,4,3] := by
      ext; simp [oneMore,anchors,members]
    refine ⟨?_,?_,?_⟩
    · rw [eq,exact_four (by omega : 24 < 48*i)]
      omega
    · simp [HasSeed,oneMore,anchors]
    simp [oneMore,anchors];omega
  obtain ⟨pi,ij,mj⟩ := edgeData.2.2.1 _ p
  change 0 < i at pi
  change i < j at ij
  change j ≤ 70 at mj
  have eq : (twoMore (i,j) : Set ℕ) = members [48*j,48*i,24,4,3] := by
    ext; simp [twoMore,oneMore,anchors,members]
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    exact (joint_rule proof pi ij mj).mpr p
  · simp [HasSeed,twoMore,oneMore,anchors]
  simp [twoMore,oneMore,anchors];omega

theorem catalog_rule (proof : Evidence) (S : Set ℕ) :
    Family S ↔ ∃ u ∈ catalog, S=(u : Set ℕ) := by
  refine ⟨listed proof,?_⟩
  rintro ⟨u,m,rfl⟩
  exact realize proof m

def MaximalFamily (S : Set ℕ) : Prop :=
  Family S ∧ ∀ T : Set ℕ, S ⊆ T → Good T → (∀ x ∈ T, 0 < x) → T=S

theorem maximal_rule (proof : Evidence) (S : Set ℕ) :
    MaximalFamily S ↔ ∃ u ∈ terminals, S=(u : Set ℕ) := by
  rw [sizes.2.2.2.2.2]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨u,m,rfl⟩ := listed proof f
    refine ⟨u,Finset.mem_filter.mpr ⟨m,?_⟩,rfl⟩
    intro t ht inc
    have a := realize proof ht
    exact Finset.coe_injective (h t (Finset.coe_subset.mpr inc) a.1 a.2.2)
  rintro ⟨u,hu,rfl⟩
  obtain ⟨m,maxi⟩ := Finset.mem_filter.mp hu
  have a := realize proof m
  refine ⟨a,?_⟩
  intro T inc good pos
  have h : Family T := ⟨good,⟨inc a.2.1.1,inc a.2.1.2.1,inc a.2.1.2.2⟩,pos⟩
  obtain ⟨v,k,rfl⟩ := listed proof h
  rw [maxi v k (Finset.coe_subset.mp inc)]

#print axioms catalog_rule
#print axioms maximal_rule
end BCert.Seventy
