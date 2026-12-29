import PathWidth

/-! A forward and a backward sweep of the possible times. Each
column stores simultaneous upper bounds on the terminal prefix
plus the flux entering the next column. -/
namespace BCert.Paths
open BCert.Window (total)
noncomputable section

variable {f : Meter} {a n u t r : Nat} {c : Nat → Nat}

def envelope (f : Meter) (u a n : Nat) (c : Nat → Nat) :=
  ∀ t, 1 ≤ t → t ≤ u →
    (total (f.mass u) a n : Int) + level f (a+n) t u ≤ (c t : Int)

def north (f : Meter) (r : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => c 0
  | 1 => c 1
  | j+2 => min (c (j+2)) (north f r c (j+1) + f.up (j+1) r)

def south (f : Meter) (r u : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => c u
  | j+1 => min (c (u-(j+1))) (south f r u c j + f.down (u-(j+1)) r)

def sweep (f : Meter) (r u : Nat) (c : Nat → Nat) (t : Nat) :=
  min (north f r c t) (south f r u c (u-t))

theorem start (f : Meter) (u a : Nat) (ok : ∀ j, 1 ≤ j → j < u → safe f j a) :
    envelope f u a 0 (vertical f a u) := by
  intro t ht le
  have h := cost (s:=u) (t:=t) u (fun j l b => ok j (by omega) (by omega))
  simpa [level,total] using h

theorem upward (bound : envelope f u a n c)
    (ok : ∀ j, 1 ≤ j → j < u → safe f j (a+n)) :
    envelope f u a n (north f (a+n) c) := by
  intro t ht le
  induction ht with
  | refl => exact bound 1 (by decide) le
  | @step i hi ih =>
    have low : 1 ≤ i := hi
    have x := ih (by omega)
    have y := bound (i+1) (by omega) le
    have z := (ok i hi (by omega)).2
    have h : level f (a+n) (i+1) u ≤ level f (a+n) i u + (f.up i (a+n) : Int) := by
      unfold level
      rw [accum]
      omega
    cases i with
    | zero => omega
    | succ j =>
      rw [north]
      simp only [Nat.succ_eq_add_one,show j+1+1=j+2 by omega] at y h ⊢
      omega

theorem downward (bound : envelope f u a n c)
    (ok : ∀ j, 1 ≤ j → j < u → safe f j (a+n)) (d : Nat) (hd : d < u) :
    (total (f.mass u) a n : Int) + level f (a+n) (u-d) u ≤
      (south f (a+n) u c d : Int) := by
  induction d with
  | zero => simpa only [Nat.sub_zero,south] using bound u (by omega) (Nat.le_refl u)
  | succ j ih =>
    have x := ih (by omega)
    have y := bound (u-(j+1)) (by omega) (by omega)
    have z := (ok (u-(j+1)) (by omega) (by omega)).1
    have h : level f (a+n) (u-(j+1)) u ≤
        level f (a+n) (u-j) u + (f.down (u-(j+1)) (a+n) : Int) := by
      unfold level
      rw [show u-j = u-(j+1)+1 by omega,accum]
      omega
    rw [south]
    omega

theorem swept (bound : envelope f u a n c)
    (ok : ∀ j, 1 ≤ j → j < u → safe f j (a+n)) :
    envelope f u a n (sweep f (a+n) u c) := by
  intro t ht le
  have x := upward bound ok t ht le
  have y := downward bound ok (u-t) (by omega)
  rw [show u-(u-t)=t by omega] at y
  unfold sweep
  omega

#print axioms start
#print axioms upward
#print axioms downward
#print axioms swept

end
end BCert.Paths
