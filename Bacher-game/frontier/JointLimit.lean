import ExtractLimit

/-!
# Infinite cliques of simultaneous two-element extensions

The original game convention follows Sudharsan Rajendiran's statement
of Roland Bacher's MathOverflow question 401753. The argument uses the
project's fixed-seed periodicity and compatible-residue selection lemmas.
-/

namespace BCert.Residues

variable {ξ : Residues} {A : Finset ℕ} {S : Set ℕ} {x y : ℕ}

/-- Every nonempty subset of A∪{x,y} is a P position. -/
def Joint (A : Finset ℕ) (x y : ℕ) : Prop :=
  Good (insert y (insert x (A : Set ℕ)))

theorem Joint.swap (h : Joint A x y) : Joint A y x := by
  unfold Joint at *
  rwa [Set.insert_comm]

theorem joint_periodic (pos : ∀ a ∈ A, 0<a) (px : 0<x) :
    EventuallyPeriodic (Joint A x) := by
  have pp : ∀ a ∈ insert x A, 0<a := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl|h
    · exact px
    exact pos a h
  unfold Joint
  simpa only [Finset.coe_insert] using extension_periodic_finset (insert x A) pp

/-- Hold the phase fixed and allow the selected terms to come from any
    prescribed set S. The inner visits can use arbitrary integers y. -/
theorem joint_select (pos : ∀ a ∈ A, 0<a)
    (hit : Near ξ (fun x => x ∈ S ∧ Near ξ (Joint A x))) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, f i ∈ S ∧ A.sup id < f i) ∧ Tends ξ f ∧
      ∀ i j : ℕ, i < j → Joint A (f i) (f j) := by
  let R := fun b y => A.sup id < y ∧ ∀ x ∈ Finset.range (b+1),
    0<x → Near ξ (Joint A x) → Joint A x y
  have ok (b : ℕ) : Stable ξ (R b) := by
    apply stable_and
    · exact ⟨1,A.sup id+1,by decide,fun y h _ => h⟩
    apply stable_finset
    intro x _
    by_cases px : 0<x
    · by_cases row : Near ξ (Joint A x)
      · obtain ⟨m,N,pm,H⟩ := stable_of_periodic (joint_periodic pos px) row
        exact ⟨m,N,pm,fun y hy r _ _ => H y hy r⟩
      exact ⟨1,0,by decide,fun _ _ _ _ h => (row h).elim⟩
    exact ⟨1,0,by decide,fun _ _ _ h => (px h).elim⟩
  obtain ⟨f,inc,h,lim,F⟩ := select hit R ok
  refine ⟨f,inc,fun i => ⟨(h i).2.1,?_⟩,lim,?_⟩
  · obtain ⟨_,_,e,_⟩ := F i
    exact e.1
  intro i j lt
  obtain ⟨b,prev,e,_⟩ := F j
  exact e.2 _ (Finset.mem_range.mpr (Nat.lt_succ_of_le (prev i lt))) (h i).1 (h i).2.2

/-- An exact fixed-phase criterion. The threshold above the seed costs
    nothing, since both occurrences of Near quantify arbitrarily large terms. -/
theorem joint_limit_iff (ξ : Residues) (A : Finset ℕ) (pos : ∀ a ∈ A, 0<a) :
    Near ξ (fun x => Near ξ (Joint A x)) ↔
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, A.sup id < f i) ∧ Tends ξ f ∧
      ∀ i j : ℕ, i < j → Joint A (f i) (f j) := by
  constructor
  · intro h
    have hit : Near ξ (fun x => x ∈ (Set.univ : Set ℕ) ∧ Near ξ (Joint A x)) := by
      intro m pm B
      obtain ⟨x,g,e,q⟩ := h m pm B
      exact ⟨x,g,e,Set.mem_univ _,q⟩
    obtain ⟨f,inc,H,lim,G⟩ := joint_select pos hit
    exact ⟨f,inc,fun i => (H i).2,lim,G⟩
  rintro ⟨f,inc,large,lim,G⟩ m pm B
  have big := strict_large inc (fun i => lt_of_le_of_lt (Nat.zero_le _) (large i))
  obtain ⟨N,F⟩ := lim m pm
  let i := N+B
  refine ⟨f i,lt_of_le_of_lt (by dsimp [i];omega) (big i),F _ (by dsimp [i];omega),?_⟩
  intro d pd C
  obtain ⟨M,D⟩ := lim d pd
  let j := M+C+i+1
  exact ⟨f j,lt_of_le_of_lt (by dsimp [j];omega) (big j),D _ (by dsimp [j];omega),
    G i j (by dsimp [j];omega)⟩

/-- No fixed phase, no assumptions on the reservoir S. The selected
    elements are required to be positive and disjoint from A. -/
theorem joint_in_iff (A : Finset ℕ) (pos : ∀ a ∈ A, 0<a) (S : Set ℕ) :
    (∃ T : Set ℕ, T.Infinite ∧ T ⊆ S ∧ (∀ x ∈ T, 0<x ∧ x ∉ A) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Joint A x y) ↔
    ∃ ξ : Residues, Near ξ (fun x => x ∈ S ∧ Near ξ (Joint A x)) := by
  constructor
  · rintro ⟨T,H,sub,_,G⟩
    obtain ⟨ξ,near⟩ := extract H
    refine ⟨ξ,fun m pm B => ?_⟩
    obtain ⟨x,bx,r,hx⟩ := near m pm B
    refine ⟨x,bx,r,sub hx,fun d pd C => ?_⟩
    obtain ⟨y,by',s,hy⟩ := near d pd (x+C)
    exact ⟨y,by omega,s,G x hx y hy (by omega)⟩
  rintro ⟨ξ,hit⟩
  obtain ⟨f,inc,H,_,G⟩ := joint_select pos hit
  refine ⟨Set.range f,Set.infinite_range_of_injective inc.injective,?_,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (H i).1
  · rintro _ ⟨i,rfl⟩
    exact ⟨lt_of_le_of_lt (Nat.zero_le _) (H i).2,
      fun h => (H i).2.not_ge (Finset.le_sup (f:=id) h)⟩
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ ne
  rcases lt_or_gt_of_ne (show i≠j from fun e => ne (congrArg f e)) with l | l
  · exact G _ _ l
  exact (G _ _ l).swap

theorem joint_iff (A : Finset ℕ) (pos : ∀ a ∈ A, 0<a) :
    (∃ T : Set ℕ, T.Infinite ∧ (∀ x ∈ T, 0<x ∧ x ∉ A) ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → Joint A x y) ↔
    ∃ ξ : Residues, Near ξ (fun x => Near ξ (Joint A x)) := by
  simpa using joint_in_iff A pos Set.univ

#print axioms joint_select
#print axioms joint_limit_iff
#print axioms joint_in_iff
#print axioms joint_iff
end BCert.Residues
