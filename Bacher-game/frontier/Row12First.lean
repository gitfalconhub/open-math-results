import Row12Admission

/-! Ho2ru (Left to Solve #2625764) ruled out the even multiples at 72.
    Here we prove minimality over all eligible third heaps using the
    existing certificate from TableProof and a new finite query.
    The two certificate computations rely on Lean's native evaluator. -/
namespace BCert.Row12
open Multiset
variable {p k a : ℕ}

def lowAligned (p : ℕ) : Bool :=
  (List.range' 1 (p+1)).all fun k =>
    readAt table [4*p,2,1] (8*p*k) == some (decide (p<18))

set_option maxHeartbeats 0 in
theorem checked : (List.range' 1 18).all lowAligned = true := by
  native_decide

private theorem finiteAligned (hp : 0<p) (pmax : p≤18) (hk : 0<k) (kmax : k≤p+1) :
    aligned p k ↔ p<18 := by
  obtain ⟨L,law⟩ := exists_game
  have h := List.all_eq_true.mp checked p (memRange hp (by omega))
  unfold lowAligned at h
  have test := List.all_eq_true.mp h k (memRange hk (by omega))
  simp only [beq_iff_eq] at test
  have exactBit := sound law table_valid _ _ _ _ rfl test
  rw [aligned_iff law hp hk]
  unfold E P
  rw [show 2*(2*p)=4*p by ring,show 2*(4*p*k)=8*p*k by ring]
  exact exactBit.trans (by simp)

/-- At each p up to and including 18, every even multiple of 4p
    behaves alike, starting with the very first one. -/
theorem first_switch (hp : 0<p) (pmax : p≤18) (hk : 0<k) :
    aligned p k ↔ p<18 := by
  by_cases low : k≤p+1
  · exact finiteAligned hp pmax hk low
  obtain ⟨L,law⟩ := exists_game
  exact (aligned_tail law hp (by omega : p<k)).trans
    ((aligned_tail law hp (by omega : p<p+1)).symm.trans
      (finiteAligned hp pmax (by omega : 0<p+1) (by omega)))

theorem eligible (ha : 2<a) (ok : Good (members [a,2,1])) : 4 ∣ a := by
  obtain ⟨L,law⟩ := exists_game
  have u := needed (t:=[a,2,1]) ok (by simp;omega) (List.Sublist.refl _) (by simp) L law
  change a ::ₘ 2 ::ₘ 1 ::ₘ 0 ∈ L at u
  rw [cons_swap 2 1] at u
  exact Nat.dvd_of_mod_eq_zero ((Two.base law (by omega : 0<a)).mp u)

/-- 72 is the smallest eligible third heap with no successful continuation
    by an even multiple. For every smaller eligible heap *every* such
    continuation works individually. -/
theorem all_smaller (ha : 2<a) (below : a<72) (ok : Good (members [a,2,1]))
    (hk : 0<k) : Good (members [2*a*k,a,2,1]) := by
  obtain ⟨p,rfl⟩ := eligible ha ok
  rw [show 2*(4*p)*k=8*p*k by ring]
  exact (first_switch (by omega : 0<p) (by omega) hk).mpr (by omega)

theorem no_even_multiple_72 (hk : 0<k) : ¬Good (members [144*k,72,2,1]) :=
  fun g => (show ¬18<18 by decide) ((first_switch (by decide : 0<18) (by decide) hk).mp g)

/-- For the first seventeen parameters the least eventual period for all
    individual additions, including those outside 4ℕ, is exactly 8p. -/
theorem first_periods (hp : 0<p) (lt : p<18) (M : ℕ) :
    (∃ N, ∀ n≥N, Accept p (n+M) ↔ Accept p n) ↔ 8*p ∣ M :=
  least_period hp ((first_switch hp lt.le (by omega : 0<p+1)).mpr lt)

#print axioms first_switch
#print axioms eligible
#print axioms all_smaller
#print axioms no_even_multiple_72
#print axioms first_periods
end BCert.Row12
