import PathBinary

/-! Verified upper bounds from paired columns, including a test
using no readings of the target row. -/
namespace BCert.Row12.Cuts
open Travel BCert.Row12.Warm Early Crossing Falling Progression
open BCert.Second.Gap (unit rise odd north ups)
open BCert.Paths (Meter Board safe table)
open BCert.Window (Word changes)
variable {L : Set Pos} {k j r a n t limit : ℕ}
noncomputable section
variable {u : ℕ}

def high (L : Set Pos) (k t j r : ℕ) :=
  if j ≤ t then unit (rise (Travel.sample L k j) r) else unit (rising L k j r)

def low (L : Set Pos) (k t j r : ℕ) :=
  if j ≤ t then unit (Falling.edge (Travel.sample L k j) r) else unit ((caps L k j).drop r)

theorem simple_board (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k) (t u : ℕ) :
    Board (meter L k (a+n)) (cap L k t) u a n := by
  refine ⟨fun _ _ hj _ lo hi => bounded law hk hj (by omega) (by omega) _,
    fun _ _ hj _ lo hi => shift law hk hj (by omega) hi fit,
    fun j r _ _ lo hi => covers law hk (by omega) (by omega) t j,
    fun j r _ _ _ _ => (separated (Travel.sample L k j) r).1⟩

theorem rise_board (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k) (t u : ℕ) :
    Board (upMeter L k (a+n)) (high L k t) u a n := by
  refine ⟨fun _ _ hj _ lo hi => up_safe law hk hj (by omega) (by omega) _,
    fun _ _ hj _ lo hi => shift law hk hj (by omega) hi fit,?_,
    fun j r _ _ _ _ => (separated (Travel.sample L k j) r).1⟩
  intro j r hj _ lo hi
  have imp : rise (Travel.sample L k j) r → rising L k j r :=
    fun h => rising_sound law hk hj (by omega) (by omega) h.1 h.2
  change unit (rise _ _) ≤ high _ _ _ _ _
  unfold high unit
  grind

theorem drop_board (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k) (t u : ℕ) :
    Board (downMeter L k (a+n)) (low L k t) u a n := by
  refine ⟨fun _ _ hj _ lo hi => down_safe law hk hj (by omega) _,?_,?_,
    fun j r _ _ _ _ => (separated (Travel.sample L k j) r).2⟩
  · intro j r hj _ lo hi
    have h := route_game law hk hj (show 1 ≤ r by omega) hi fit
    simp only [BCert.Paths.step,downMeter]
    omega
  intro j r hj _ lo hi
  have imp := (caps_sound law hk hj).drop r (by omega) (by omega)
  simp only [downMeter,low]
  unfold unit
  grind

def plain (L : Set Pos) (k t a n : ℕ) :=
  2*BCert.Paths.table (meter L k (a+n)) (cap L k t) (horizon k) a n (horizon k) + 1

def viaRise (L : Set Pos) (k t a n : ℕ) :=
  let u := horizon k
  2*BCert.Paths.table (upMeter L k (a+n)) (high L k t) u a n u +
    unit ((caps L k u).one a) + unit ((caps L k u).zero (a+n)) - 1

def viaDrop (L : Set Pos) (k t a n : ℕ) :=
  let u := horizon k
  2*BCert.Paths.table (downMeter L k (a+n)) (low L k t) u a n u +
    unit ((caps L k u).zero a) + unit ((caps L k u).one (a+n)) - 1

theorem ends (law : IsPSet L) (hk : 5 ≤ k) (hu : 1 ≤ u) (fit : r < k) :
    unit (Travel.sample L k u r) ≤ unit ((caps L k u).one r) ∧
    1 ≤ unit (Travel.sample L k u r) + unit ((caps L k u).zero r) := by
  have h := caps_sound law hk hu
  by_cases on : Travel.sample L k u r
  · simp [unit,on,h.one r fit on]
  simp [unit,on,h.zero r fit on]

theorem plain_cost (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k) (t : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ plain L k t a n := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  have hu : 1 ≤ horizon k := by unfold horizon; omega
  have d := BCert.Paths.result (simple_board law hk ha fit t _) hu
  change ups (Travel.sample L k (horizon k)) a n ≤ _ at d
  have v := BCert.Second.Gap.variation (Travel.sample L k (horizon k)) a n
  have x : unit (Travel.sample L k (horizon k) a) ≤ 1 := by unfold unit; split <;> omega
  unfold plain
  omega

theorem rise_cost (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k) (t : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ viaRise L k t a n := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  have hu : 1 ≤ horizon k := by unfold horizon; omega
  have d := BCert.Paths.result (rise_board law hk ha fit t _) hu
  change ups (Travel.sample L k (horizon k)) a n ≤ _ at d
  have v := BCert.Second.Gap.variation (Travel.sample L k (horizon k)) a n
  have x := (ends law hk hu (by omega : a < k)).1
  have y := (ends law hk hu fit).2
  simp only [viaRise]
  omega

theorem drop_cost (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k) (t : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ viaDrop L k t a n := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  have hu : 1 ≤ horizon k := by unfold horizon; omega
  have d := BCert.Paths.result (drop_board law hk ha fit t _) hu
  change dropTotal (Travel.sample L k (horizon k)) a n ≤ _ at d
  have v := drop_count (Travel.sample L k (horizon k)) a n
  have x := (ends law hk hu (by omega : a < k)).2
  have y := (ends law hk hu fit).1
  simp only [viaDrop]
  omega

#print axioms simple_board
#print axioms rise_board
#print axioms drop_board
#print axioms plain_cost
#print axioms rise_cost
#print axioms drop_cost

end
end BCert.Row12.Cuts
