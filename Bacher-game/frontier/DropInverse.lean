import DropJump

/-!
For repeated 01 the leading zero and the final one need only two
single-bit tests in the preceding row. The internal marks remain rises
on the 10 edges. This includes a single 01 and an empty word.
-/
namespace BCert.Row12.Falling
open Travel BCert.Row12.Warm Crossing
open BCert.Second.Gap (odd Band out outRule)
variable {L : Set Pos} {k j r a n t u : ℕ}

def inverse (w : ℕ → Prop) (a n : ℕ) :=
  ∀ t, t < n → ¬w (a+2*t) ∧ w (a+2*t+1)

def westZero (L : Set Pos) (k j a : ℕ) :=
  ¬ E L (2*k-1) (slot k (j+1) a-1)

def eastZero (L : Set Pos) (k j r : ℕ) :=
  ¬ odd (field L) (2*k) (mid k j r)

def inverseCost (L : Set Pos) (k j a n : ℕ) :=
  (0 < n ∧ (westZero L k j a ∨ eastZero L k j (a+2*n-1))) ∨
    ∃ s, s+1 < n ∧ mark L k j (a+2*s+1)

theorem first_zero {p : BCert.Second.Field} {i y : ℕ}
    (l : BCert.Second.Laws p) (b : Band i y)
    (off : ¬out p i y) (w : p.E (i-1) (y+i-1)) :
    p.E i y ∧ ¬BCert.Second.Gap.old p i y := by
  have := b.row
  have := b.room
  have mid : p.E i y := by
    apply Classical.byContradiction
    intro h
    apply off
    exact (outRule l b).mpr ⟨fun z => ((l.e (by omega) (by omega)).mp z).2.1 w,
      fun z => ((l.e (by omega) (by omega)).mp z).1 w,h⟩
  exact ⟨mid,((l.e (by omega) (by omega)).mp mid).2.2.1⟩

theorem initial (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (ha : 1 ≤ a) (fit : a < k)
    (off : ¬Travel.sample L k (j+1) a) (free : ¬westZero L k j a) :
    E L (2*k) (mid k j a) ∧ ¬Travel.sample L k j a := by
  have w : E L (2*k-1) (slot k (j+1) a-1) := Classical.byContradiction free
  rw [slot_mid] at w
  rw [←out_eq L k j] at off
  rw [←old_eq L k j]
  exact first_zero (secondLaws law) (band_ok hk hj ha fit) off w

theorem inner_edge {w : ℕ → Prop} {s : ℕ} (h : inverse w a n) (hs : s+1<n) :
    edge w (a+2*s+1) := by
  have v := (h (s+1) hs).1
  rw [show a+2*(s+1)=a+2*s+1+1 by omega] at v
  exact ⟨(h s (by omega)).2,v⟩

theorem inverse_step (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (ha : 1 ≤ a) (fit : a+2*n ≤ k)
    (h : inverse (Travel.sample L k (j+1)) a n) (free : ¬inverseCost L k j a n) :
    inverse (Travel.sample L k j) a n := by
  have internal (s : ℕ) (hs : s+1<n) :
      E L (2*k) (mid k j (a+2*s+1+1)) ∧
      odd (field L) (2*k) (mid k j (a+2*s+1)) ∧
      ¬Travel.sample L k j (a+2*s+1+1) :=
    force_game law hk hj (by omega) (by omega) (inner_edge h hs)
      (fun z => free (.inr ⟨s,hs,z⟩))
  intro s hs
  have pair := h s hs
  have mid : E L (2*k) (Warm.mid k j (a+2*s)) ∧ ¬Travel.sample L k j (a+2*s) := by
    cases s with
    | zero =>
      exact initial law hk hj ha (by omega) pair.1 (fun z => free (.inl ⟨hs,.inl z⟩))
    | succ s =>
      obtain ⟨m,_,v⟩ := internal s hs
      rw [show a+2*(s+1)=a+2*s+1+1 by omega]
      exact ⟨m,v⟩
  have z : odd (field L) (2*k) (Warm.mid k j (a+2*s+1)) := by
    by_cases more : s+1<n
    · exact (internal s more).2.1
    rw [show a+2*s+1=a+2*n-1 by omega]
    exact Classical.byContradiction (fun z => free (.inl ⟨by omega,.inr z⟩))
  exact ⟨mid.2,next_game law hk hj (by omega) (by omega) pair.1 pair.2 z mid.1⟩

theorem inverse_latest (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+2*n ≤ k)
    (h : inverse (Travel.sample L k u) a n) :
    (∀ v, t ≤ v → v ≤ u → inverse (Travel.sample L k v) a n) ∨
      ∃ j, t ≤ j ∧ j < u ∧ inverseCost L k j a n ∧ ¬inverse (Travel.sample L k j) a n ∧
        ∀ v, j < v → v ≤ u → inverse (Travel.sample L k v) a n := by
  exact last_change (w:=fun v => inverse (Travel.sample L k v) a n)
    (c:=fun j => inverseCost L k j a n) le
    (fun _ up => inverse_step law hk (Nat.le_trans ht up) ha fit) h

#print axioms initial
#print axioms inverse_step
#print axioms inverse_latest
end BCert.Row12.Falling
