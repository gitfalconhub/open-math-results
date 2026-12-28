import ThinScan
import LastOdd

/-!
At even samples a positive prediction with width one is equivalent
to a preceding odd pulse followed by all of the even guards.
-/
namespace BCert.Second.Trace
open Classical

variable {p : Field} {i j r t : Nat}

private theorem zero_never_yes (p : Field) (i j : Nat) : ¬(scan p i 0 j).yes := by
  rw [scan]
  split
  · split
    · exact id
    intro h
    exact Nat.not_le_of_lt (step_bound p i j).1 h.1
  exact id

private theorem thin_no {w : Nat} (hw : w ≤ 1) (hi : 0 < i) (hj : 2*i+1 ≤ j) :
    (scan p i w j).no ↔ reset p i j ∨ (scan p i w (j-i)).yes := by
  have cost := step_bound p i j
  rw [scan, dif_pos ⟨hj,hi⟩]
  by_cases stop : reset p i j
  · simp [stop, kill]
  rw [if_neg stop, show w-step p i j = 0 by omega]
  simp [blend, zero_never_yes, stop]

private theorem west_time (hr : 1 ≤ r) (fit : 2*r < i) (t : Nat) :
    (atX i t r - 2)/i = t := by
  unfold atX
  rw [show i*t+2*r-2 = i*t+(2*r-2) by omega, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt (by omega), Nat.add_zero]

private theorem even_scan (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r) (fit : 2*r < i)
    (ht : 2 ≤ t) (ev : t%2 = 0) :
    (scan p i 1 (atX i t r)).yes ↔
      p.E (i-1) (atX i t r - 1) ∧ (scan p i 1 (atX i (t-1) r)).no := by
  let x := atX i t r
  have big : 2*i+2 ≤ x := high ht hr
  have g1 : ¬openH p i (x-1) := by simp [openH, x, gate_eq hr fit, ev]
  have g2 : ¬openH p i (x-1-1) := by
    rw [show x-1-1 = x-2 by omega]
    simp [openH, x, west_time hr fit, ev]
  have step1 : step p i x = 1 := by simp [step, g1]
  have west : (scan p i 0 (x-1)).no ↔ p.E (i-1) (x-1) := by
    rw [thin_no (by omega) (by omega) (by omega)]
    simp [zero_never_yes, reset, g2]
  have lag : x-i = atX i (t-1) r := time_eq (by omega) i r
  change (scan p i 1 x).yes ↔ p.E (i-1) (x-1) ∧ _
  rw [scan, dif_pos (show 2*i+1 ≤ x ∧ 0 < i by omega)]
  by_cases fresh : reset p i x
  · rw [if_pos fresh]
    have north : p.E (i-1) x := fresh.resolve_right (fun h => g1 h.1)
    have block := ((l.e (by omega) (by omega)).mp north).2.1
    simp [kill, block]
  rw [if_neg fresh, step1, lag]
  simp [blend, west]

private theorem odd_reset (l : Laws p) (hi : 6 ≤ i) (hr : 1 ≤ r) (fit : 2*r < i)
    (ht : 4 ≤ t) (ev : t%2 = 0) (guard : p.E (i-1) (atX i t r - 1)) :
    reset p i (atX i (t-1) r) ↔
      ¬Z p (i-1) (atX i (t-1) r - 1) ∧ Z p (i-1) (atX i (t-1) r - 2) := by
  have big := high (i := i) (t := t) (by omega) hr
  have north := ((l.e (by omega) (by omega)).mp guard).2.2.1
  rw [show atX i t r - 1 - (i-1) = atX i t r - i by omega, time_eq (by omega)] at north
  have odd : (t-1)%2 = 1 := by omega
  simp [reset, openH, north, gate_eq hr fit, west_time hr fit, odd]

private theorem last_step (p : Field) (i r : Nat) (ht : 4 ≤ t) (ev : t%2 = 0) :
    LastOdd p i t r ↔ p.E (i-1) (atX i t r - 1) ∧
      ((¬Z p (i-1) (atX i (t-1) r - 1) ∧ Z p (i-1) (atX i (t-1) r - 2)) ∨
        LastOdd p i (t-2) r) := by
  constructor
  · rintro ⟨s,hs,lt,odd,absent,prev,guards⟩
    refine ⟨guards t lt (by omega) ev, ?_⟩
    by_cases just : s = t-1
    · subst s
      exact .inl ⟨absent,prev⟩
    exact .inr ⟨s,hs,by omega,odd,absent,prev,fun v lo up => guards v lo (by omega)⟩
  rintro ⟨now, ⟨absent,prev⟩ | ⟨s,hs,lt,odd,absent,prev,guards⟩⟩
  · refine ⟨t-1,by omega,by omega,by omega,absent,prev,?_⟩
    intro v lo up _
    rwa [show v = t by omega]
  refine ⟨s,hs,by omega,odd,absent,prev,?_⟩
  intro v lo up even
  by_cases same : v = t
  · rwa [same]
  exact guards v lo (by omega) even

private theorem early_blank (p : Field) (fit : 2*r < i) (ht : t ≤ 1) :
    scan p i 1 (atX i t r) = blank := by
  have h := Nat.mul_le_mul_left i ht
  rw [scan, dif_neg (show ¬(2*i+1 ≤ atX i t r ∧ 0 < i) by unfold atX; omega)]

theorem exact_yes {p : Field} {i t r : Nat} (l : Laws p) (hi : 6≤i)
    (hr : 1≤r) (fit : 2*r<i) (ev : t%2=0) :
    (scan p i 1 (atX i t r)).yes ↔ LastOdd p i t r := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 4
    · have no : ¬LastOdd p i t r := by
        rintro ⟨s,hs,lt,odd,_⟩
        omega
      by_cases low : t ≤ 1
      · rw [early_blank p fit low]
        exact iff_of_false id no
      rw [even_scan l hi hr fit (by omega) ev, early_blank p fit (by omega)]
      exact iff_of_false (fun h => h.2) no
    rw [even_scan l hi hr fit (by omega) ev, last_step p i r (by omega) ev]
    apply and_congr_right
    intro guard
    have big := high (i := i) (t := t-1) (by omega) hr
    rw [thin_no (by omega) (by omega) (by omega), odd_reset l hi hr fit (by omega) ev guard,
      time_eq (by omega), show t-1-1 = t-2 by omega, ih (t-2) (by omega) (by omega)]

end BCert.Second.Trace

#print axioms BCert.Second.Trace.exact_yes
