import DropInverse
import SecondChanges

/-!
A full-variation block can only be created by events in row 2k-1.
On the aligned progression the six-site block starts below its maximum
at reading two, by the independently certified SecondStrip result.
-/
namespace BCert.Row12.Falling
open BCert.Window Travel
variable {L : Set Pos} {k j a n t u : ℕ}

theorem full_pairs {w : Word} (pos : 0 < n)
    (h : 2*n-1 ≤ changes w a (2*n-1)) :
    repeated w a n ∨ inverse w a n := by
  have p := SecondStrip.full h
  by_cases on : w a
  · left
    intro s hs
    have x := p (2*s) (by omega)
    have y := p (2*s+1) (by omega)
    rw [←Nat.add_assoc] at y
    exact ⟨x.mpr (iff_of_true on (by omega)),fun g => by have := (y.mp g).mp on;omega⟩
  right
  intro s hs
  have x := p (2*s) (by omega)
  have y := p (2*s+1) (by omega)
  rw [←Nat.add_assoc] at y
  exact ⟨fun g => on ((x.mp g).mpr (by omega)),y.mpr (iff_of_false on (by omega))⟩

private theorem every {w : Word} {m : ℕ}
    (h : ∀ r, r < m → ¬(w (a+r) ↔ w (a+r+1))) : changes w a m = m := by
  unfold changes
  induction m with
  | zero => rfl
  | succ m ih =>
    have d : delta w (a+m) = 1 := by rw [delta,if_neg (h m (by omega))]
    rw [Window.total,ih (fun r hr => h r (by omega)),d]

theorem pairs_full {w : Word} (h : repeated w a n ∨ inverse w a n) :
    changes w a (2*n-1) = 2*n-1 := by
  apply every
  intro r hr
  have cur : r/2<n := by omega
  by_cases even : r%2=0
  · rw [show r=2*(r/2) by omega]
    rcases h with down|up
    · exact fun q => (down _ cur).2 (q.mp (down _ cur).1)
    exact fun q => (up _ cur).1 (q.mpr (up _ cur).2)
  have next : r/2+1<n := by omega
  rw [show a+r+1=a+2*(r/2+1) by omega,show a+r=a+2*(r/2)+1 by omega]
  rcases h with down|up
  · exact fun q => (down _ cur).2 (q.mpr (down _ next).1)
  exact fun q => (up _ next).1 (q.mp (up _ cur).2)

/-- This version reads only the earlier row. -/
def eitherCost (L : Set Pos) (k j a n : ℕ) :=
  cost L k j a n ∨ inverseCost L k j a n

/-- The event can be restricted to the actual orientation upon creation. -/
def matched (L : Set Pos) (k j a n : ℕ) :=
  (repeated (Travel.sample L k (j+1)) a n ∧ cost L k j a n) ∨
  (inverse (Travel.sample L k (j+1)) a n ∧ inverseCost L k j a n)

theorem paid_step (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (ha : 1 ≤ a) (fit : a+2*n ≤ k) (pos : 0 < n)
    (h : 2*n-1 ≤ changes (Travel.sample L k (j+1)) a (2*n-1))
    (free : ¬matched L k j a n) :
    2*n-1 ≤ changes (Travel.sample L k j) a (2*n-1) := by
  apply le_of_eq
  symm
  apply pairs_full
  rcases full_pairs pos h with down|up
  · exact .inl (step law hk hj ha fit down (fun g => free (.inl ⟨down,g⟩)))
  exact .inr (inverse_step law hk hj ha fit up (fun g => free (.inr ⟨up,g⟩)))

/-- Select the last non-full reading. This incurs one matched payment,
even when the orientation of the later full blocks changes. -/
theorem last_low (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+2*n ≤ k) (pos : 0 < n)
    (low : changes (Travel.sample L k t) a (2*n-1) < 2*n-1)
    (h : 2*n-1 ≤ changes (Travel.sample L k u) a (2*n-1)) :
    ∃ j, t ≤ j ∧ j < u ∧ matched L k j a n ∧
      changes (Travel.sample L k j) a (2*n-1) < 2*n-1 ∧
      ∀ v, j < v → v ≤ u → changes (Travel.sample L k v) a (2*n-1) = 2*n-1 := by
  have p := last_change (w:=fun v => 2*n-1 ≤ changes (Travel.sample L k v) a (2*n-1))
    (c:=fun j => matched L k j a n) le
    (fun _ up => paid_step law hk (Nat.le_trans ht up) ha fit pos) h
  rcases p with all | ⟨j,lb,ub,fee,off,rest⟩
  · exact (Nat.not_le.mpr low (all t le_rfl le)).elim
  exact ⟨j,lb,ub,fee,Nat.lt_of_not_le off,fun v hv e => pairs_full (full_pairs pos (rest v hv e))⟩

/-- The aligned second reading gives a genuine strict starting bound. -/
theorem six_last (law : IsPSet L) (align : 465585120 ∣ k+1) (stop : 2 ≤ u)
    (h : 5 ≤ changes (Travel.sample L k u) 8 5) :
    ∃ j, 2 ≤ j ∧ j < u ∧ matched L k j 8 3 ∧
      changes (Travel.sample L k j) 8 5 ≤ 4 ∧
      ∀ v, j < v → v ≤ u → changes (Travel.sample L k v) 8 5 = 5 := by
  have big := Nat.le_of_dvd (by omega : 0 < k+1) align
  have low := SecondStrip.at_most_four law align
  obtain ⟨j,lb,ub,fee,off,rest⟩ := last_low (n:=3) (a:=8) law (by omega)
    (by decide : 1≤2) stop (by decide) (by omega) (by decide) (Nat.lt_succ_of_le low) h
  exact ⟨j,lb,ub,fee,Nat.le_of_lt_succ off,rest⟩

/-- A pure preceding-row necessary condition. All five interior edges
are included once, with only three boundary tests. -/
def sixCost (L : Set Pos) (k j : ℕ) :=
  extra L k j 8 ∨ westZero L k j 8 ∨ eastZero L k j 13 ∨
    ∃ r, 8 ≤ r ∧ r ≤ 12 ∧ mark L k j r

theorem project_six (f : matched L k j 8 3) : sixCost L k j := by
  rcases f with ⟨_,⟨_,b⟩|⟨s,hs,g⟩⟩ | ⟨_,⟨_,b|b⟩|⟨s,hs,g⟩⟩
  · exact .inl b
  · exact .inr (.inr (.inr ⟨8+2*s,by omega,by omega,g⟩))
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl b))
  exact .inr (.inr (.inr ⟨8+2*s+1,by omega,by omega,g⟩))

theorem six_variation (law : IsPSet L) (align : 465585120 ∣ k+1) (stop : 2 ≤ u) :
    changes (Travel.sample L k u) 8 5 ≤ 4 ∨
      ∃ j, 2 ≤ j ∧ j < u ∧ sixCost L k j := by
  by_cases low : changes (Travel.sample L k u) 8 5 ≤ 4
  · exact .inl low
  obtain ⟨j,lb,ub,fee,_⟩ := six_last law align stop (by omega)
  exact .inr ⟨j,lb,ub,project_six fee⟩

#print axioms full_pairs
#print axioms pairs_full
#print axioms last_low
#print axioms six_last
#print axioms six_variation
end BCert.Row12.Falling
