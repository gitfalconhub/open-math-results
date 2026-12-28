import ThinScan

/-!
Only w+3 columns per quotient enter the decision at budget w.
Their positions are stated as integer shifts, so a strip crossing
the first column of a quotient needs no separate convention.
-/
namespace BCert.Second.Trace
open Classical BCert.Window
noncomputable section

def Reads (p q : Field) (i w j : Nat) : Prop :=
  ∀ x s t : Nat, 2*i ≤ x+1 → s ≤ w+2 → x+s+t*i = j →
    (p.E (i-1) x = q.E (i-1) x) ∧ (Z p (i-1) x = Z q (i-1) x)

variable {p q : Field} {i w j r s a n t : Nat}

theorem vertical (h : Reads p q i w j) (high : i ≤ j) :
    Reads p q i w (j-i) := by
  intro x s t b d eq
  exact h x s (t+1) b d (by rw [Nat.succ_mul];omega)

theorem across (h : Reads p q i w j) (hs : s ≤ w) (up : s ≤ j) :
    Reads p q i (w-s) (j-s) := by
  intro x r t b d eq
  exact h x (r+s) t b (by omega) (by omega)

theorem same (h : Reads p q i w j) (hi : 0<i) (hj : 2*i+1≤j) :
    reset p i j = reset q i j ∧ step p i j = step q i j := by
  have e := (h j 0 0 (by omega) (by omega) (by simp)).1
  have b := (h (j-1) 1 0 (by omega) (by omega) (by simp;omega)).2
  have c := (h (j-2) 2 0 (by omega) (by omega) (by simp;omega)).2
  unfold step reset openH
  rw [e,b,c]
  exact ⟨rfl,rfl⟩

theorem ignore {x y z : Bits} {ok : Prop} (no : ¬ok) :
    blend ok x z = blend ok y z := by simp [blend,no]

theorem scan_local (h : Reads p q i w j) :
    scan p i w j = scan q i w j := by
  induction j using Nat.strongRecOn generalizing w with
  | ind j ih =>
    unfold scan
    split
    · rename_i high
      obtain ⟨r,s⟩ := same h high.2 high.1
      rw [r,s]
      have vert := ih (j-i) (by omega) (vertical h (by omega))
      rw [vert]
      by_cases f : step q i j ≤ w
      · have size := step_bound q i j
        rw [ih (j-step q i j) (by omega) (across h f (by omega))]
      · split
        · rfl
        exact ignore f
    rfl

/-- A prediction is also valid for any other legal field with
the same thin input, independently of all its other values. -/
theorem pin_remote (l : Laws q) (d : DLaw q) (hi : 4≤i) (h : Reads p q i w j)
    (m : marked (scan p i w j)) :
    q.E i j ↔ (scan p i w j).yes := by
  rw [scan_local h] at m ⊢
  exact pin (scan_sound l d hi w j) m

theorem remote_bound (l : Laws q) (d : DLaw q) (hi : 4≤i)
    (h : ∀ r, a≤r → r≤a+n → Reads p q i w (atX i t r)) :
    changes (band q i t) a n ≤ estimate p i w t a n :=
  ceiling_ge (fun r b c m => pin_remote l d hi (h r b c) m)

#print axioms scan_local
#print axioms pin_remote
#print axioms remote_bound
end
end BCert.Second.Trace
