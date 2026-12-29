import DropCaps

/-! Quantitative bound on an arbitrary subinterval. The endpoint
correction uses the same upstream one and zero tests as the interior.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Early Progression Finset
open BCert.Window (changes)
open BCert.Second.Gap (unit)
open scoped Classical
variable {L : Set Pos} {k a n r t : ℕ}

theorem drop_cap (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    (downs (Travel.sample L k t) a n).card ≤
      (packed (caps L k t).drop a n).card := by
  apply maximal
  intro r h
  obtain ⟨b,d⟩ := mem_filter.mp h
  have z := mem_Ico.mp b
  exact ⟨b,(caps_sound law hk ht).drop r (by omega) (by omega) d,
    fun p => d.2 (mem_filter.mp p).2.1⟩

noncomputable def endpoints (a n : ℕ) (v : Caps) :=
  2*(packed v.drop a n).card + unit (v.one (a+n)) + unit (v.zero a) - 1

theorem cap_changes (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    changes (Travel.sample L k t) a n ≤ endpoints a n (caps L k t) := by
  have h := caps_sound law hk ht
  have u := h.one (a+n) fit
  have z := h.zero a (by omega)
  have e := count_down (Travel.sample L k t) a n
  have f := drop_cap law hk ht ha fit
  have left : 1 ≤ unit (Travel.sample L k t a) + unit ((caps L k t).zero a) := by
    by_cases p : Travel.sample L k t a
    · simp [unit,p]
    simp [unit,p,z p]
  have right : unit (Travel.sample L k t (a+n)) ≤ unit ((caps L k t).one (a+n)) := by
    by_cases p : Travel.sample L k t (a+n)
    · simp [unit,p,u p]
    simp [unit,p]
  unfold endpoints
  omega

theorem endpoint_cost (a n : ℕ) (v : Caps) :
    endpoints a n v ≤ 2*(packed v.drop a n).card + 1 := by
  unfold endpoints unit
  split_ifs <;> omega

theorem cap_physical (law : IsPSet L) (hk : 5 ≤ k)
    (ha : 1 ≤ a) (fit : a+n < k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ endpoints a n (caps L k (horizon k)) := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  exact cap_changes law hk (by unfold horizon; omega) ha fit

#print axioms drop_cap
#print axioms cap_changes
#print axioms endpoint_cost
#print axioms cap_physical
end BCert.Row12.Falling
