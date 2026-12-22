import MixedExtension

/-! Exact remaining tests for the simultaneous addition of two aligned hits.
The criterion includes every subset of the seed of size at least two. -/
namespace BCert
open Multiset
variable {s : Finset ℕ} {x y : ℕ} {L : Set Pos}

private theorem add_two_val (hx : AlignedHit s x) (hy : AlignedHit s y) (ne : x ≠ y)
    {c : Finset ℕ} (sub : c ⊆ s) :
    (insert x (insert y c) : Finset ℕ).val = x ::ₘ y ::ₘ c.val := by
  have nx : x ∉ c := fun h => (hx.large (sub h)).false
  have ny : y ∉ c := fun h => (hy.large (sub h)).false
  rw [Finset.insert_val_of_notMem (by simp [ne,nx]),Finset.insert_val_of_notMem ny]

/-- For aligned individual hits, all tests involving at most one old heap
reduce to the pair. The tests with two or more old heaps are retained. -/
theorem joint_iff (law : IsPSet L) (pos : ∀ a ∈ s, 0<a)
    (hx : AlignedHit s x) (hy : AlignedHit s y) (ne : x ≠ y) :
    Good (insert x (insert y (s : Set ℕ))) ↔
      PairWindow.pair x y ∈ L ∧
        ∀ c : Finset ℕ, c ⊆ s → 2 ≤ c.card → x ::ₘ y ::ₘ c.val ∈ L := by
  constructor
  · intro g
    have all (c : Finset ℕ) (sub : c ⊆ s) : x ::ₘ y ::ₘ c.val ∈ L := by
      rw [← add_two_val hx hy ne sub]
      apply g L law _ (by simp)
      intro a h
      change a ∈ (insert x (insert y c) : Finset ℕ) at h
      simp only [Finset.mem_insert] at h
      rcases h with rfl|rfl|m
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (sub m))
    exact ⟨all ∅ (Finset.empty_subset _),fun c sub _ => all c sub⟩
  · rintro ⟨pair,rest⟩ K k U hn inc
    by_cases xu : x ∈ U
    · by_cases yu : y ∈ U
      · let c := (U.erase x).erase y
        have sub : c ⊆ s := by
          intro a ha
          obtain ⟨ay,h⟩ := Finset.mem_erase.mp ha
          obtain ⟨ax,h⟩ := Finset.mem_erase.mp h
          exact (Set.mem_insert_iff.mp ((Set.mem_insert_iff.mp (inc h)).resolve_left ax)).resolve_left ay
        have eq : insert x (insert y c) = U := by
          unfold c
          rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨ne.symm,yu⟩),Finset.insert_erase xu]
        have V := add_two_val hx hy ne sub
        rw [eq] at V
        apply (same_outcome law k _).mp
        rw [V]
        by_cases big : 2 ≤ c.card
        · exact rest c sub big
        by_cases empty : c.card=0
        · rw [Finset.card_eq_zero.mp empty]
          exact pair
        obtain ⟨a,e⟩ := Finset.card_eq_one.mp (show c.card=1 by omega)
        have ha : a ∈ s := sub (by simp [e])
        rw [e,Finset.singleton_val]
        have t := (aligned_triple law (pos a ha) hx.1 hy.1 (hx.2.2 a ha) (hy.2.2 a ha)).mpr pair
        unfold BacherTriple.tri at t
        rw [cons_swap a x,cons_swap a y] at t
        exact t
      · apply hx.2.1 K k U hn
        intro a ha
        rcases Set.mem_insert_iff.mp (inc ha) with rfl|m
        · exact Set.mem_insert _ _
        rcases Set.mem_insert_iff.mp m with rfl|m
        · exact (yu ha).elim
        exact Set.mem_insert_of_mem _ m
    · apply hy.2.1 K k U hn
      intro a ha
      rcases Set.mem_insert_iff.mp (inc ha) with rfl|m
      · exact (xu ha).elim
      exact m

/-- With at most one seed heap there are no tests left beyond the pair. -/
theorem small_joint_iff (law : IsPSet L) (pos : ∀ a ∈ s, 0<a)
    (hx : AlignedHit s x) (hy : AlignedHit s y) (ne : x ≠ y) (hs : s.card ≤ 1) :
    Good (insert x (insert y (s : Set ℕ))) ↔ PairWindow.pair x y ∈ L := by
  rw [joint_iff law pos hx hy ne]
  refine and_iff_left ?_
  intro c sub size
  have := Finset.card_le_card sub
  omega

/-- For two seed heaps the pair and the complete four-heap position suffice. -/
theorem two_joint_iff (law : IsPSet L) (pos : ∀ a ∈ s, 0<a)
    (hx : AlignedHit s x) (hy : AlignedHit s y) (ne : x ≠ y) (hs : s.card = 2) :
    Good (insert x (insert y (s : Set ℕ))) ↔
      PairWindow.pair x y ∈ L ∧ x ::ₘ y ::ₘ s.val ∈ L := by
  rw [joint_iff law pos hx hy ne]
  apply and_congr_right'
  constructor
  · exact fun h => h s (Finset.Subset.refl _) hs.ge
  · intro h c sub size
    rw [Finset.eq_of_subset_of_card_le sub (by omega)]
    exact h

#print axioms joint_iff
#print axioms small_joint_iff
#print axioms two_joint_iff
end BCert
