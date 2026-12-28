import DropTrace
import LocalClock

/-! Moving one site to the right costs only a one-step delay.
No constraint on the relative shape of the observation times is needed. -/
namespace BCert.Second.Trace
open BCert.Window BCert.Window.Directed
open Classical
noncomputable section

def halt (p : Field) (i n r : Nat) :=
  let x := atX i (2*n+1) r
  p.E (i-1) (x+i) ∨ ¬clear p i x

def lastTime (p : Field) (i r : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if 1≤n ∧ halt p i n r then n+1 else lastTime p i r n

def twoClock (p : Field) (i T r : Nat) :=
  max (lastTime p i r T) (if 1<r then lastTime p i (r-1) T - 1 else 1)

def snapshot (p : Field) (i : Nat) (c : Nat → Nat) : Word :=
  fun r => horizontal p i (c r) r

variable {p : Field} {i n r T s : Nat} {c : Nat → Nat}

theorem last_bounds (p : Field) (i r T : Nat) (ht : 1≤T) :
    1 ≤ lastTime p i r T ∧ lastTime p i r T ≤ T := by
  induction T with
  | zero => omega
  | succ j ih =>
    by_cases pos : 1≤j
    · have h := ih pos
      rw [lastTime]
      split <;> omega
    rw [show j=0 by omega]
    simp [lastTime]

theorem last_after (hn : 1≤n) (le : n<T) (q : halt p i n r) :
    n < lastTime p i r T := by
  induction T with
  | zero => omega
  | succ j ih =>
    rw [lastTime]
    split
    · omega
    · rename_i no
      by_cases same : j=n
      · exact (no (by rwa [same,and_iff_right hn])).elim
      exact ih (by omega)

theorem shift_bounds (p : Field) (i r T : Nat) (ht : 1≤T) :
    lastTime p i r T ≤ twoClock p i T r ∧ twoClock p i T r ≤ T := by
  have f := last_bounds p i r T ht
  have g := last_bounds p i (r-1) T ht
  unfold twoClock
  split <;> omega

theorem left_shift (p : Field) (i T : Nat) (hr : 1≤r) :
    lastTime p i r T ≤ twoClock p i T (r+1) + 1 := by
  rw [twoClock,if_pos (by omega : 1<r+1),Nat.add_sub_cancel]
  omega

theorem quiet_column (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (hr : 1≤r) (fit : 2*r<i) :
    retreat (horizontal p i) (lastTime p i r T) T r ∧
    preserve (horizontal p i) (lastTime p i r T) T r := by
  have one := (last_bounds p i r T ht).1
  constructor
  · intro n lo up yes
    apply Classical.byContradiction
    intro no
    have q := gains l d hi (nextBand (t:=2*n) hi (by omega) (by omega) hr fit).1
    rw [← jump,show 2*n+1+1=2*(n+1) by omega,jump i (2*n) r,Nat.add_sub_cancel] at q
    exact (Nat.not_lt.mpr lo) (last_after (by omega) up (.inr (by rw [jump];exact (q yes no).2)))
  intro n lo up left old
  apply Classical.byContradiction
  intro bad
  have q := (forces (t:=2*n) l hi (by omega) (by omega) hr fit).2.2.2
  rw [show 2*n+2=2*(n+1) by omega] at q
  exact (Nat.not_lt.mpr lo) (last_after (by omega) up (.inl (q bad left old)))

theorem visible (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (hr : 1≤r) (fit : 2*r<i) (lo : twoClock p i T r ≤ c r) (up : c r ≤ T)
    (yes : horizontal p i T r) : snapshot p i c r :=
  earlier (quiet_column l d hi ht hr fit).1 yes
    (Nat.le_trans (shift_bounds p i r T ht).1 lo) up

theorem exact_right (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (hr : 1≤r) (fit : 2*(r+1)<i)
    (lo : twoClock p i T (r+1) ≤ c (r+1)) (up : c (r+1) ≤ T)
    (left : horizontal p i T r) :
    horizontal p i T (r+1) ↔ snapshot p i c (r+1) := by
  refine ⟨visible l d hi ht (by omega) fit lo up,?_⟩
  have f := (quiet_column l d hi ht hr (by omega)).1
  have g := (quiet_column (r:=r+1) l d hi ht (by omega) fit).2
  have q := left_shift p i T hr
  have b := (shift_bounds p i (r+1) T ht).1
  exact neighbor f g left (by omega) (by omega) up

theorem every_drop (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (hr : 1≤r) (fit : 2*(r+1)<i)
    (lo : twoClock p i T r ≤ c r) (up : c r ≤ T)
    (nextLo : twoClock p i T (r+1) ≤ c (r+1)) (nextUp : c (r+1) ≤ T)
    (x : dropAt (horizontal p i T) r) : dropAt (snapshot p i c) r :=
  ⟨visible l d hi ht hr (by omega) lo up x.1,
    fun h => x.2 ((exact_right l d hi ht hr fit nextLo nextUp x.1).mpr h)⟩

#print axioms last_after
#print axioms shift_bounds
#print axioms quiet_column
#print axioms visible
#print axioms exact_right
#print axioms every_drop
end
end BCert.Second.Trace
