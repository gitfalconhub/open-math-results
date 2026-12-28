import DropGame
import IntervalExact

namespace BCert.Row12.Powers
open BCert.Second BCert.Second.Trace BCert.Window BCert.Window.Directed
open BCert.Row12.Warm Travel Progression UnitRows
open scoped Classical
variable {L : Set Pos} {k a b j n r : ℕ}

noncomputable def times (L : Set Pos) (k : ℕ) :=
  front (field L) (2*k) (Early.horizon k)

noncomputable def priorWord (L : Set Pos) (k : ℕ) := earlyWord L k (times L k)

noncomputable def firstSite (L : Set Pos) (k r : ℕ) :=
  beginAt (field L) (2*k) (times L k) r (Early.horizon k)

theorem firstSite_bounds (L : Set Pos) (k : ℕ) (hr : 1≤r) :
    1 ≤ firstSite L k r ∧ firstSite L k r ≤ r :=
  begin_bounds _ _ _ hr _

theorem firstSite_mono (L : Set Pos) (k : ℕ) (ha : 1≤a) (le : a≤b) :
    firstSite L k a ≤ firstSite L k b :=
  begin_le _ _ _ ha le _

theorem recover (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (fit : r<k) :
    Ends.atHeap L k r ↔ ∀ j, firstSite L k r ≤ j → j ≤ r → priorWord L k j := by
  rw [heap_sample]
  have ht : 1≤Early.horizon k := by unfold Early.horizon;omega
  have ok := front_ready (field L) (2*k) ht
  exact exact_interval (secondLaws law) (dRule law) (by omega) ht ok hr (by omega)
    (ok.1 r hr).2 le_rfl

theorem holeSpacing (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : b<k)
    (lo : a≤j) (up : j≤b) (left : Ends.atHeap L k a)
    (off : ¬Ends.atHeap L k j) (right : Ends.atHeap L k b) :
    a+1 < firstSite L k b := by
  rw [heap_sample] at left off right
  exact hole_barrier (secondLaws law) (dRule law) (by omega) (by unfold Early.horizon;omega)
    (front_ready _ _ (by unfold Early.horizon;omega)) ha (by omega) lo up left off right

theorem no_request (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (fit : r+2<k)
    (left : Ends.atHeap L k r) (off : ¬Ends.atHeap L k (r+1))
    (right : Ends.atHeap L k (r+2)) :
    firstSite L k (r+2)=r+2 ∧
    ∀ t, times L k (r+2)<t → t≤Early.horizon k →
      E L (2*k-1) (slot k t (r+2)-1) := by
  rw [heap_sample] at left off right
  have ht : 1≤Early.horizon k := by unfold Early.horizon;omega
  have h := singleton_test (secondLaws law) (dRule law) (i:=2*k) (by omega) ht
    (front_ready _ _ ht) hr (by omega) left off right
  refine ⟨h.1,?_⟩
  intro t lo up
  by_contra bad
  have need : wants (field L) (2*k) (r+2) t := bad
  have gt := latest_request lo up need
  have nil : request (field L) (2*k) (r+2) (times L k (r+2)) (Early.horizon k) = 0 := h.2
  omega

def earlyDrop (L : Set Pos) (k r : ℕ) :=
  stretch (priorWord L k) (firstSite L k r) r ∧ ¬priorWord L k (r+1)

theorem exactDrops (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (fit : r+1<k) :
    dropAt (Ends.atHeap L k) r ↔ earlyDrop L k r := by
  have o := firstSite_mono L k hr (by omega : r≤r+1)
  have b := (firstSite_bounds L k (r:=r+1) (by omega)).2
  have left := recover law hk hr (by omega : r<k)
  have right := recover law hk (r:=r+1) (by omega) fit
  constructor
  · rintro ⟨u,v⟩
    refine ⟨left.mp u,fun on => v (right.mpr ?_)⟩
    intro x lo hi
    by_cases eq : x=r+1
    · rwa [eq]
    exact left.mp u x (by omega) (by omega)
  rintro ⟨u,v⟩
  exact ⟨left.mpr u,fun on => v (right.mp on _ b le_rfl)⟩

noncomputable def earlyCount (L : Set Pos) (k a n : ℕ) :=
  total (fun r => Runs.bit (earlyDrop L k r)) a n

theorem exactChanges (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) + Runs.bit (Ends.atHeap L k a) =
      2*earlyCount L k a n + Runs.bit (Ends.atHeap L k (a+n)) := by
  rw [←sameCount,drop_formula]
  have eq : drops (Ends.atHeap L k) a n = earlyCount L k a n := by
    apply Nat.le_antisymm <;> apply total_pt <;> intro r lo up <;>
      rw [exactDrops law hk (by omega) (by omega)]
  rw [eq]

#print axioms firstSite_bounds
#print axioms firstSite_mono
#print axioms recover
#print axioms holeSpacing
#print axioms no_request
#print axioms exactDrops
#print axioms exactChanges
end BCert.Row12.Powers
