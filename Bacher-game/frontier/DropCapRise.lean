import DropCaps
import DropInverse

/-!
Rise test using only the preceding physical row. When the western
northern bit is high and the projected bit before the right middle
site is high, a rise is necessarily inherited. No seam is needed.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Crossing
open BCert.Second (Field Laws)
open BCert.Second.Gap (Band out old odd clearLag)
open BCert.Second.Falling (westDoor door upper_ok activates following)
variable {L : Set Pos} {k j r t : ℕ}

def riseTest (p : Field) (i y : ℕ) (u v : Prop) :=
  (p.E (i-1) (y+i+1) ∨ westDoor p i (y+2)) ∧
  (u ∨ ¬odd p i (y+2) ∨ westDoor p i (y+2)) ∧
  (p.E (i-1) (y+i-1) → odd p i (y+2) → v)

theorem riseTest_ok {p : Field} {i y : ℕ} {u v : Prop}
    (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (prior : old p i (y+2) → u) (inheritance : ¬old p i y → old p i (y+2) → v)
    (off : ¬out p i y) (on : out p i (y+2)) : riseTest p i y u v := by
  have g : ((y+2-2)/i)%2=1 := by rw [Nat.add_sub_cancel]; exact b.mid
  refine ⟨?_,?_,?_⟩
  · have west : out p i (y+2-2) → False := by rwa [Nat.add_sub_cancel]
    have a := (upper_ok l b' g prior west on).2.1.resolve_left id
    rwa [show y+2+i-1=y+i+1 by omega] at a
  · by_cases a : old p i (y+2)
    · exact .inl (prior a)
    right
    rcases activates l b' g on a with n|h
    · right
      apply door l b' g
      rw [show y+2-1=y+1 by omega]
      exact Classical.byContradiction (fun x => clearLag l b b' off on x n)
    exact h
  intro w z
  have f := first_zero l b off w
  exact inheritance f.2 (following l b b' off on z f.1)

/-- An index s refers to time s+1, as for levels. -/
def riseLevels (p : Field) (k : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | s+1, r =>
    (levels p k (s+1)).zero r ∧ (levels p k (s+1)).one (r+1) ∧
    riseTest p (2*k) (mid k (s+1) r) ((levels p k s).one (r+1)) (riseLevels p k s r)

def rising (L : Set Pos) (k t r : ℕ) := riseLevels (field L) k (t-1) r

theorem rising_sound (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (hr : 1 ≤ r) (fit : r+1<k)
    (off : ¬Travel.sample L k t r) (on : Travel.sample L k t (r+1)) :
    rising L k t r := by
  induction ht with
  | refl => exact trivial
  | @step j hj ih =>
    cases j with
    | zero => exact (Nat.not_succ_le_zero _ hj).elim
    | succ s =>
      have h := caps_sound law hk (show 1 ≤ s+1+1 by omega)
      refine ⟨h.zero r (by omega) off,h.one (r+1) fit on,?_⟩
      have b := band_ok hk hj hr (by omega : r<k)
      have b' := band_ok hk hj (by omega : 1≤r+1) fit
      rw [step_mid] at b'
      have prior := (caps_sound law hk hj).one (r+1) fit
      rw [←old_eq L k (s+1),step_mid] at prior
      simp only [←old_eq L k (s+1),step_mid] at ih
      rw [←out_eq L k (s+1)] at off
      rw [←out_eq L k (s+1),step_mid] at on
      exact riseTest_ok (secondLaws law) b b' prior ih off on

#print axioms riseTest_ok
#print axioms rising_sound
end BCert.Row12.Falling
