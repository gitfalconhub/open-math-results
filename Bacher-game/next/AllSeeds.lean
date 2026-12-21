import Rows

/-!
An application of fixed-pile periodicity to every nonempty finite subset
of every enlarged seed in Roland Bacher's game (MO 401753).
For prior work on periodicity see Wang's answer, mathoverflow.net/a/518491,
and Toolbloxindex's fixed-pile recurrence.
-/
namespace BCert
open Multiset

/-- Any two sets satisfying the game rule agree, since each follower has smaller sum. -/
theorem same_outcome {L K : Set Pos} (l : IsPSet L) (k : IsPSet K) (p : Pos) :
    p ∈ L ↔ p ∈ K := by
  induction p using WellFounded.induction (measure (fun q : Pos => q.sum)).wf with
  | h p ih =>
    rw [l p, k p]
    exact ⟨fun a q m hq => a q m ((ih q (decreases m)).mpr hq),
      fun a q m hq => a q m ((ih q (decreases m)).mp hq)⟩

private theorem seed_sub {s : List ℕ} {x : ℕ} :
    members s ⊆ members (x::s) := fun _ h => List.mem_cons.mpr (.inr h)

/-- A fresh element extends a good seed exactly when all tests that contain
the new element pass. The empty sublist accounts for the new singleton. -/
theorem extension_tests {L : Set Pos} (law : IsPSet L) (s : List ℕ)
    (nd : s.Nodup) {x : ℕ} (fresh : x ∉ s) :
    Good (members (x::s)) ↔ Good (members s) ∧
      ∀ c ∈ s.sublists, (↑(x::c) : Pos) ∈ L := by
  constructor
  · intro g
    refine ⟨fun K k U hn hu => g K k U hn (Set.Subset.trans hu seed_sub), ?_⟩
    intro c hc
    exact needed g (List.nodup_cons.mpr ⟨fresh,nd⟩)
      ((List.mem_sublists.mp hc).cons_cons x) (by simp) L law
  · rintro ⟨g,tests⟩ K k U hn hu
    by_cases hx : x ∈ U
    · let c := s.filter fun y => decide (y ∈ U)
      have sub : c.Sublist s := List.filter_sublist
      have ndc : (x::c).Nodup := (List.nodup_cons.mpr ⟨fresh,nd⟩).sublist (sub.cons_cons x)
      have eq : (↑(x::c) : Pos) = U.val := by
        apply le_antisymm
        · rw [le_iff_subset (coe_nodup.mpr ndc)]
          intro y hy
          rcases List.mem_cons.mp (mem_coe.mp hy) with rfl | m
          · exact hx
          · exact of_decide_eq_true (List.mem_filter.mp m).2
        · rw [le_iff_subset U.nodup]
          intro y hy
          apply mem_coe.mpr
          apply List.mem_cons.mpr
          rcases List.mem_cons.mp (hu hy) with rfl | m
          · exact Or.inl rfl
          · exact Or.inr (List.mem_filter.mpr ⟨m,decide_eq_true hy⟩)
      rw [←eq]
      exact (same_outcome law k _).mp (tests c (List.mem_sublists.mpr sub))
    · apply g K k U hn
      intro y hy
      rcases List.mem_cons.mp (hu hy) with rfl | m
      · exact (hx hy).elim
      · exact m

private theorem fresh_large (s : List ℕ) (x : ℕ) (hx : s.sum < x) : x ∉ s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.sum_cons] at hx
    exact fun h => (List.mem_cons.mp h).elim (by omega) (ih (by omega))

/-- For every finite seed, testing the entire enlarged set and all its
nonempty subsets is eventually periodic in the added value. -/
theorem extension_periodic (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) (nd : s.Nodup) :
    EventuallyPeriodic (fun x => Good (members (x::s))) := by
  obtain ⟨L,l⟩ := exists_game
  let f := fun (c : List ℕ) (x : ℕ) => (↑(x::c) : Pos) ∈ L
  have h : ∀ c ∈ s.sublists, EventuallyPeriodic (f c) := by
    intro c hc
    exact row_periodic l c (fun a ha => hs _ ((List.mem_sublists.mp hc).subset ha))
  obtain ⟨N,p,hp,step⟩ := all_periodic s.sublists f h
  refine ⟨N+s.sum+1,p,hp,?_⟩
  intro x hx
  change Good (members ((x+p)::s)) ↔ Good (members (x::s))
  rw [extension_tests l s nd (fresh_large s (x+p) (by omega)),
      extension_tests l s nd (fresh_large s x (by omega))]
  exact and_congr_right' (step x (by omega))

theorem extension_periodic_finset (s : Finset ℕ) (hs : ∀ a ∈ s, 0 < a) :
    EventuallyPeriodic (fun x => Good (insert x (s : Set ℕ))) := by
  have eq : ∀ x : ℕ, members (x::s.toList) = insert x (s : Set ℕ) := by
    intro x
    ext y
    simp [members]
  simp_rw [←eq]
  exact extension_periodic s.toList
    (fun a ha => hs _ (Finset.mem_toList.mp ha)) s.nodup_toList

/-- If a complete period beyond the threshold contains no successful addition,
every good superset of the seed lies below that threshold. -/
theorem window_obstruction (s : List ℕ) (N p : ℕ) (hp : 0 < p)
    (step : ∀ x ≥ N, Good (members ((x+p)::s)) ↔ Good (members (x::s)))
    (empty : ∀ x, N ≤ x → x < N+p → ¬ Good (members (x::s)))
    (S : Set ℕ) (g : Good S) (inc : members s ⊆ S) :
    S ⊆ {x | x < N} := by
  have no : ∀ x ≥ N, ¬ Good (members (x::s)) := by
    intro x
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro hx
      by_cases b : x < N+p
      · exact empty x hx b
      · have e : x-p+p=x := by omega
        have st := step (x-p) (by omega)
        rw [e] at st
        exact fun h => ih (x-p) (by omega) (by omega) (st.mp h)
  intro x hx
  change x < N
  by_contra! ge
  apply no x ge
  intro L law U hn hu
  apply g L law U hn
  intro y hy
  rcases List.mem_cons.mp (hu hy) with rfl | m
  · exact hx
  · exact inc m

theorem window_finite (s : List ℕ) (N p : ℕ) (hp : 0 < p)
    (step : ∀ x ≥ N, Good (members ((x+p)::s)) ↔ Good (members (x::s)))
    (empty : ∀ x, N ≤ x → x < N+p → ¬ Good (members (x::s)))
    (S : Set ℕ) (g : Good S) (inc : members s ⊆ S) :
    S.Finite := by
  have bound := window_obstruction s N p hp step empty S g inc
  apply (Finset.range N).finite_toSet.subset
  exact fun x hx => Finset.mem_range.mpr (bound hx)

#print axioms extension_tests
#print axioms extension_periodic
#print axioms extension_periodic_finset
#print axioms window_finite
end BCert
