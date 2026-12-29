import GapBound
import GapUnion

/-! A coarse but direct union bound for every ordinary window.
No interior bit of the new sample is needed for its right hand side. -/
namespace BCert.Row12.Crossing
open Travel BCert.Row12.Warm Early BCert.Window BCert.Second BCert.Second.Gap
open scoped Classical
variable {L : Set Pos} {k j a n r : ℕ}

variable {t b : ℕ}

noncomputable def margin (L : Set Pos) (k j r : ℕ) :=
  unit (Gap.store (field L) (2*k) (mid k j r))

noncomputable def price (L : Set Pos) (k j r : ℕ) :=
  unit (fee (field L) (2*k) (mid k j r))

theorem one (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j) (time : j<horizon k)
    (hr : 1 ≤ r) (up : r+1<k) :
    unit (rise (Travel.sample L k (j+1)) r) + margin L k j (r+1) ≤
      unit (rise (Travel.sample L k j) r) + price L k j r + margin L k j r := by
  have b := band_ok hk hj hr (by omega : r<k)
  have b' := band_ok hk hj (by omega : 1 ≤ r+1) up
  rw [step_mid] at b'
  simp only [rise,margin,price,←out_eq L k j,←old_eq L k j,step_mid]
  exact single (secondLaws law) (Powers.dRule law) b b' (by omega) (seam_ok law hk time up)

theorem strip (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j) (time : j<horizon k)
    (ha : 1 ≤ a) (fit : a+n<k) :
    ups (Travel.sample L k (j+1)) a n + margin L k j (a+n) ≤
      ups (Travel.sample L k j) a n + Window.total (price L k j) a n +
      margin L k j a := by
  induction n with
  | zero => simp [ups,Window.total]
  | succ n ih =>
    have h := one law hk hj time (by omega : 1 ≤ a+n) (by omega)
    have e := ih (by omega)
    unfold ups at e ⊢
    rw [Window.total,Window.total,Window.total,←Nat.add_assoc a n 1]
    omega

noncomputable def boundary (L : Set Pos) (k t b r : ℕ) :=
  Window.total (fun j => margin L k j r) t b

theorem combined (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (stop : t+b ≤ horizon k) (ha : 1 ≤ a) (fit : a+n<k) :
    ups (Travel.sample L k (t+b)) a n + boundary L k t b (a+n) ≤
      ups (Travel.sample L k t) a n + Flow.rect (price L k) t b a n +
        boundary L k t b a := by
  induction b with
  | zero => simp [boundary,Flow.rect,Window.total]
  | succ b ih =>
    have h := strip law hk (by omega : 1 ≤ t+b) (by omega) ha fit
    have e := ih (by omega)
    unfold boundary Flow.rect at e ⊢
    rw [Window.total,Window.total,Window.total,←Nat.add_assoc t b 1]
    omega

theorem physical (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (stop : t+b = horizon k) (ha : 1 ≤ a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) + 2*boundary L k t b (a+n) ≤
      2*ups (Travel.sample L k t) a n + 2*Flow.rect (price L k) t b a n +
        2*boundary L k t b a + 1 := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n + _ ≤ _
  rw [←stop]
  have x := combined law hk ht stop.le ha fit
  have v := Gap.variation (Travel.sample L k (t+b)) a n
  have w : unit (Travel.sample L k (t+b) a) ≤ 1 := by unfold unit;split <;> omega
  omega

#print axioms one
#print axioms strip
#print axioms combined
#print axioms physical

end BCert.Row12.Crossing
