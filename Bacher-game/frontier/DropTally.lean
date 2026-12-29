import DropInverse
import DropNet
import GapLedger

/-!
A signed variation estimate. Across any number of time steps only
one ordinary west bit per step is needed at the left boundary.
All other positive terms are directed rises in two projections of
the preceding physical row.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Crossing
open BCert.Second.Gap (unit Flow)
open BCert.Second.Falling (hold toll unrestricted_seam net balance_left balance_right)
open BCert.Window
variable {L : Set Pos} {k j r t b a n : ℕ}
noncomputable section

def dropTotal (w : Word) (a n : ℕ) :=
  Window.total (fun r => unit (Falling.edge w r)) a n

def credit (L : Set Pos) (k j r : ℕ) :=
  unit (hold (field L) (2*k) (mid k j r))

def tariff (L : Set Pos) (k j r : ℕ) :=
  toll (field L) (2*k) (mid k j r)

def westBill (L : Set Pos) (k t b a : ℕ) :=
  Window.total (fun j => unit (westZero L k j a)) t b

def side (L : Set Pos) (k t b a : ℕ) :=
  Window.total (fun j => credit L k j a) t b

theorem drop_count (w : Word) (a n : ℕ) :
    changes w a n + unit (w a) = 2*dropTotal w a n + unit (w (a+n)) := by
  induction n with
  | zero => simp [changes,dropTotal,Window.total]
  | succ n ih =>
    have d : delta w (a+n) + unit (w (a+n)) =
        2*unit (Falling.edge w (a+n)) + unit (w (a+n+1)) := by
      by_cases x : w (a+n) <;> by_cases y : w (a+n+1) <;>
        simp [delta,unit,Falling.edge,x,y]
    unfold changes dropTotal at *
    rw [Window.total,Window.total,←Nat.add_assoc a n 1]
    omega

theorem net_game (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r+1 < k) :
    unit (Falling.edge (Travel.sample L k (j+1)) r) + credit L k j (r+1) ≤
      unit (Falling.edge (Travel.sample L k j) r) + credit L k j r + tariff L k j r := by
  have s := band_ok hk hj hr (by omega : r<k)
  have q := band_ok hk hj (by omega : 1 ≤ r+1) fit
  rw [step_mid] at q
  have sm := unrestricted_seam (secondLaws law) (by omega) s (by omega)
    (by unfold mid;rw [Nat.mul_assoc 2 k];omega)
  simp only [Falling.edge,credit,tariff,←out_eq L k j,←old_eq L k j,step_mid]
  exact net (secondLaws law) (Powers.dRule law) (by omega) s q sm

theorem leading_bit (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r < k) :
    credit L k j r + unit (Travel.sample L k j r) ≤
      unit (Travel.sample L k (j+1) r) + unit (westZero L k j r) := by
  rw [←old_eq L k j,←out_eq L k j,westZero,slot_mid]
  exact balance_left (secondLaws law) (band_ok hk hj hr fit)

theorem final_bit (L : Set Pos) (k j r : ℕ) :
    unit (Travel.sample L k (j+1) r) ≤ credit L k j r +
      unit (Travel.sample L k j r) + unit (eastZero L k j r) := by
  rw [←old_eq L k j,←out_eq L k j]
  exact balance_right (field L) (2*k) (mid k j r)

theorem strip (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (ha : 1 ≤ a) (fit : a+n < k) :
    dropTotal (Travel.sample L k (j+1)) a n + credit L k j (a+n) ≤
      dropTotal (Travel.sample L k j) a n + credit L k j a +
      Window.total (tariff L k j) a n := by
  induction n with
  | zero => simp [dropTotal,Window.total]
  | succ n ih =>
    have e := net_game law hk hj (by omega : 1 ≤ a+n) (by omega)
    have u := ih (by omega)
    unfold dropTotal at u ⊢
    rw [Window.total,Window.total,Window.total,←Nat.add_assoc a n 1]
    omega

theorem cumulative (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    dropTotal (Travel.sample L k (t+b)) a n + side L k t b (a+n) ≤
      dropTotal (Travel.sample L k t) a n + side L k t b a +
      Flow.rect (tariff L k) t b a n := by
  induction b with
  | zero => simp [side,Flow.rect,Window.total]
  | succ b ih =>
    have e := strip law hk (by omega : 1 ≤ t+b) ha fit
    unfold side Flow.rect at ih ⊢
    rw [Window.total,Window.total,Window.total,←Nat.add_assoc t b 1]
    omega

theorem collapse (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a < k) :
    side L k t b a + unit (Travel.sample L k t a) ≤
      unit (Travel.sample L k (t+b) a) + westBill L k t b a := by
  induction b with
  | zero => simp [side,westBill,Window.total]
  | succ b ih =>
    have e := leading_bit law hk (by omega : 1 ≤ t+b) ha fit
    unfold side westBill at ih ⊢
    rw [Window.total,Window.total,←Nat.add_assoc t b 1]
    omega

/-- The upper bound keeps the exact two endpoint changes and the
unused credit on the right. All physical times are allowed. -/
theorem directed_variation (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    let v := Travel.sample L k
    changes (v (t+b)) a n + unit (v t a) + unit (v t (a+n)) + 2*side L k t b (a+n) ≤
    changes (v t) a n + unit (v (t+b) a) + unit (v (t+b) (a+n)) +
      2*(Flow.rect (tariff L k) t b a n + westBill L k t b a) := by
  have x := cumulative (b:=b) law hk ht ha fit
  have y := collapse (b:=b) law hk ht ha (by omega)
  have u := drop_count (Travel.sample L k t) a n
  have v := drop_count (Travel.sample L k (t+b)) a n
  dsimp only
  omega

/-- With the two endpoint bits discarded, the increase is bounded
entirely by earlier-row data and one global constant. -/
theorem upstream_variation (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    changes (Travel.sample L k (t+b)) a n ≤ changes (Travel.sample L k t) a n +
      2*(Flow.rect (tariff L k) t b a n + westBill L k t b a + 1) := by
  have h := directed_variation (b:=b) law hk ht ha fit
  have z (P : Prop) : unit P ≤ 1 := by unfold unit;split <;> omega
  have r := z (Travel.sample L k (t+b) a)
  have u := z (Travel.sample L k (t+b) (a+n))
  dsimp only at h
  omega

#print axioms net_game
#print axioms leading_bit
#print axioms final_bit
#print axioms cumulative
#print axioms collapse
#print axioms directed_variation
#print axioms upstream_variation
end
end BCert.Row12.Falling
