import DropTally
import DropRoute

/-!
A collision of directed rises costs at most one unit unless the run
of northern ones starting there reaches a particular three-one
projection. The spatial limit is the right end of the tested window.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Crossing
open BCert.Second.Gap (unit Flow north odd)
open BCert.Second.Falling (reserve charge collision unrestricted_seam route reserve_le saving)
open BCert.Window
variable {L : Set Pos} {k j r a n t b limit : ℕ}

/-- A three-one projection reached through a consecutive run of
northern ones with odd projections also present. No future sample
or current-row ordinary bit is used. -/
def linked (L : Set Pos) (k limit j r : ℕ) :=
  ∃ v, r ≤ v ∧ v < limit ∧ BCert.Second.Falling.trap (field L) (2*k) (mid k j v) ∧
    ∀ s, r ≤ s → s < v →
      north (field L) (2*k) (mid k j s) ∧ odd (field L) (2*k) (mid k j s)

noncomputable section
def carried (L : Set Pos) (k limit j r : ℕ) :=
  unit (reserve (field L) (2*k) (mid k j r) (linked L k limit j r))

def rebate (L : Set Pos) (k limit j r : ℕ) :=
  unit (collision (field L) (2*k) (mid k j r) ∧ ¬linked L k limit j (r+1))

def reduced (L : Set Pos) (k limit j r : ℕ) :=
  charge (field L) (2*k) (mid k j r) (linked L k limit j (r+1))

theorem saving_game (L : Set Pos) (k limit j r : ℕ) :
    reduced L k limit j r + rebate L k limit j r = tariff L k j r :=
  saving _ _ _ _

theorem route_game (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (step : r < limit) (fit : limit < k) :
    unit (Falling.edge (Travel.sample L k (j+1)) r) + carried L k limit j (r+1) ≤
    unit (Falling.edge (Travel.sample L k j) r) + carried L k limit j r + reduced L k limit j r := by
  have s := band_ok hk hj hr (by omega : r<k)
  have q := band_ok hk hj (by omega : 1 ≤ r+1) (by omega : r+1<k)
  rw [step_mid] at q
  have sm := unrestricted_seam (secondLaws law) (by omega) s (by omega)
    (by unfold mid;rw [Nat.mul_assoc 2 k];omega)
  simp only [Falling.edge,carried,reduced,←out_eq L k j,←old_eq L k j,step_mid]
  refine route (secondLaws law) (Powers.dRule law) (by omega) s q sm
    (left_gate hr (by omega)) ?_ ?_
  · exact fun h => ⟨r,le_rfl,step,h,fun _ lo hi => by omega⟩
  intro z h _ rest
  obtain ⟨v,l,u,w,f⟩ := rest
  refine ⟨v,by omega,u,w,?_⟩
  intro m low high
  by_cases e : m=r
  · subst m
    exact ⟨z,h⟩
  exact f m (by omega) high

theorem route_strip (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (ha : 1 ≤ a) (up : a+n ≤ limit) (fit : limit < k) :
    dropTotal (Travel.sample L k (j+1)) a n + carried L k limit j (a+n) ≤
      dropTotal (Travel.sample L k j) a n + carried L k limit j a +
      Window.total (reduced L k limit j) a n := by
  induction n with
  | zero => simp [dropTotal,Window.total]
  | succ n ih =>
    have e := route_game law hk hj (by omega : 1 ≤ a+n) (by omega) fit
    have u := ih (by omega)
    unfold dropTotal at u ⊢
    rw [Window.total,Window.total,Window.total,←Nat.add_assoc a n 1]
    omega

/-- The same western test as in the ordinary signed bound. -/
theorem route_aggregate (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    dropTotal (Travel.sample L k (t+b)) a n + unit (Travel.sample L k t a) +
      Window.total (fun j => carried L k (a+n) j (a+n)) t b ≤
    dropTotal (Travel.sample L k t) a n + unit (Travel.sample L k (t+b) a) +
      Flow.rect (reduced L k (a+n)) t b a n + westBill L k t b a := by
  induction b with
  | zero => simp [Flow.rect,westBill,Window.total]
  | succ b ih =>
    have main := route_strip law hk (by omega : 1≤t+b) ha le_rfl fit
    have bound : carried L k (a+n) (t+b) a ≤ credit L k (t+b) a := reserve_le _ _ _ _
    have edge := leading_bit law hk (by omega : 1 ≤ t+b) ha (by omega)
    unfold Flow.rect westBill at ih ⊢
    rw [Window.total,Window.total,Window.total,←Nat.add_assoc t b 1]
    omega

theorem route_variation (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    let v := Travel.sample L k
    changes (v (t+b)) a n + unit (v t a) + unit (v t (a+n)) +
      2*Window.total (fun j => carried L k (a+n) j (a+n)) t b ≤
    changes (v t) a n + unit (v (t+b) a) + unit (v (t+b) (a+n)) +
      2*(Flow.rect (reduced L k (a+n)) t b a n + westBill L k t b a) := by
  have x := route_aggregate (b:=b) law hk ht ha fit
  have u := drop_count (Travel.sample L k t) a n
  have v := drop_count (Travel.sample L k (t+b)) a n
  dsimp only
  omega

theorem reduced_bound (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    changes (Travel.sample L k (t+b)) a n ≤ changes (Travel.sample L k t) a n +
      2*(Flow.rect (reduced L k (a+n)) t b a n + westBill L k t b a + 1) := by
  have h := route_variation (b:=b) law hk ht ha fit
  have z (P : Prop) : unit P ≤ 1 := by unfold unit;split <;> omega
  have r := z (Travel.sample L k (t+b) a)
  have u := z (Travel.sample L k (t+b) (a+n))
  dsimp only at h
  omega

#print axioms saving_game
#print axioms route_game
#print axioms route_aggregate
#print axioms route_variation
#print axioms reduced_bound
end
end BCert.Row12.Falling
