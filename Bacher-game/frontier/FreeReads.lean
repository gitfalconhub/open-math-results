import LinkedRuns
import Stair
import NoSplit

/-!
Read each site at its own time, with no slope restriction.
The two neighboring sites enter the update at different times.
Only the bits before (or at) the respective cuts enter the links.
-/
namespace BCert.Window.Runs
open Classical
noncomputable section

def Joined (w : Nat → Word) (c : Nat → Nat) (i : Nat) :=
  diag w c i ∧ diag w c (i+1) ∧
  (∀ t, c (i+1) ≤ t → t+1 < c i → w (t+1) i) ∧
  (∀ t, c i ≤ t → t < c (i+1) → w t (i+1))

def Reads (w : Nat → Word) (c : Nat → Nat) (T a n : Nat) :=
  ∀ i, a ≤ i → i ≤ a+n → c i ≤ T ∧ Regular w (c i) T i

variable {w : Nat → Word} {c : Nat → Nat} {l h a n T i t : Nat}

theorem follow (r : Regular w (c i) T i) (hi : c i ≤ T) (yes : w T i)
    (t : Nat) (up : t ≤ T) : past w c t i :=
  back r yes (Nat.le_max_right _ _) (Nat.max_le.mpr ⟨up,hi⟩)

theorem pass_left (q : Joined w c i) (go : c (i+1) ≤ t)
    (u : past w c (t+1) i) : w (t+1) i := by
  by_cases h : c i ≤ t+1
  · rwa [past,Nat.max_eq_left h] at u
  exact q.2.2.1 t go (by omega)

theorem pass_right (q : Joined w c i) (go : c i ≤ t)
    (u : past w c t (i+1)) : w t (i+1) := by
  by_cases h : c (i+1) ≤ t
  · rwa [past,Nat.max_eq_left h] at u
  exact q.2.2.2 t go (by omega)

theorem connected (scan : Reads w c T a n) (lo : a ≤ l) (hi : h ≤ a+n)
    (links : linked (Joined w c) l h) (u : w T l) (v : w T h)
    (t : Nat) (up : t ≤ T) : ∀ j, l ≤ j → j ≤ h → past w c t j := by
  have left (le : l ≤ h) (q : Nat) (qt : q ≤ T) : past w c q l :=
    follow (scan l lo (by omega)).2 (scan l lo (by omega)).1 u q qt
  have right (le : l ≤ h) (q : Nat) (qt : q ≤ T) : past w c q h :=
    follow (scan h (by omega) hi).2 (scan h (by omega) hi).1 v q qt
  induction t with
  | zero =>
    intro j low top
    by_cases same : j=h
    · subst j
      exact right low 0 up
    simpa [past,diag] using (links j low (by omega)).1
  | succ t ih =>
    have old := ih (by omega)
    intro j low top
    induction low with
    | refl => exact left top _ up
    | @step i le prev =>
      have lower : l≤i := le
      have next : i+1≤h := top
      by_cases endpt : i+1=h
      · rw [show i.succ=h from endpt]
        exact right (by omega) _ up
      have oldHere := old (i+1) (by omega) next
      by_cases go : c (i+1) ≤ t
      · have onLeft := pass_left (links i lower (by omega)) go (prev (by omega))
        have onRight := pass_right (links (i+1) (by omega) (by omega)) go
          (old _ (by omega) (by omega))
        rw [past,Nat.max_eq_left go] at oldHere
        rw [past,Nat.max_eq_left (by omega : c (i+1) ≤ t.succ)]
        exact ((scan (i+1) (by omega) (by omega)).2 t go up).2 onLeft oldHere onRight
      rw [past,Nat.max_eq_right (by omega : t ≤ c (i+1))] at oldHere
      rw [past,Nat.max_eq_right (by omega : t.succ ≤ c (i+1))]
      exact oldHere

def capacity (w : Nat → Word) (c : Nat → Nat) (a n : Nat) :=
  2 * segments (diag w c) (Joined w c) a n

theorem flexible (scan : Reads w c T a n) :
    changes (w T) a n + bit (w T a) + bit (w T (a+n)) ≤ capacity w c a n := by
  apply component_changes
  · intro j lo hi on
    obtain ⟨le,reg⟩ := scan j lo hi
    exact back reg on (Nat.le_refl _) le
  · intro j _ _ q
    exact q.1
  intro u r lo step top links left right
  have h := connected scan lo top links left right T (Nat.le_refl _) r step (by omega)
  rwa [past,Nat.max_eq_left (scan r (by omega) (by omega)).1] at h

#print axioms connected
#print axioms flexible
end
end BCert.Window.Runs
