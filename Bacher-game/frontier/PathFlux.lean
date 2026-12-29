import Windows

/-! A cut can use a different time on every edge. We keep both
signs of the horizontal flux. A positive flux costs at a downward
step in time, a negative flux at an upward step. -/
namespace BCert.Paths
open BCert.Window (total)
noncomputable section

structure Meter where
  mass : Nat → Nat → Nat
  flux : Nat → Nat → Int
  fee : Nat → Nat → Nat
  down : Nat → Nat → Nat
  up : Nat → Nat → Nat

def accum (c : Nat → Int) : Nat → Int
  | 0 => 0
  | j+1 => accum c j + c j

def level (f : Meter) (r t u : Nat) : Int :=
  accum (fun j => f.flux j r) u - accum (fun j => f.flux j r) t

def vertical (f : Meter) (r s t : Nat) :=
  total (fun j => f.down j r) t (s-t) + total (fun j => f.up j r) s (t-s)

def later (f : Meter) (r t u : Nat) :=
  total (fun j => f.fee j r) t (u-t)

/-- The inequalities at a single site and the edge to its right. -/
def safe (f : Meter) (t r : Nat) :=
  f.flux t r ≤ (f.down t r : Int) ∧ -(f.up t r : Int) ≤ f.flux t r
def step (f : Meter) (t r : Nat) :=
  (f.mass (t+1) r : Int) + f.flux t (r+1) ≤
    (f.mass t r : Int) + f.flux t r + (f.fee t r : Int)

variable {f : Meter} {s t u r a n : Nat}

private theorem major {c : Nat → Int} {d : Nat → Nat} (le : t ≤ s)
    (h : ∀ j, t ≤ j → j < s → c j ≤ (d j : Int)) :
    accum c s - accum c t ≤ (total d t (s-t) : Int) := by
  induction le with
  | refl => simp [total]
  | @step s hs ih =>
    have le : t ≤ s := hs
    have z := ih (fun j l b => h j l (by omega))
    have p := h s hs (by omega)
    rw [accum,show s+1-t=s-t+1 by omega,total,show t+(s-t)=s by omega]
    omega

private theorem minor {c : Nat → Int} {d : Nat → Nat} (le : t ≤ s)
    (h : ∀ j, t ≤ j → j < s → -(d j : Int) ≤ c j) :
    accum c t - accum c s ≤ (total d t (s-t) : Int) := by
  induction le with
  | refl => simp [total]
  | @step s hs ih =>
    have le : t ≤ s := hs
    have z := ih (fun j l b => h j l (by omega))
    have p := h s hs (by omega)
    rw [accum,show s+1-t=s-t+1 by omega,total,show t+(s-t)=s by omega]
    omega

theorem cost (u : Nat)
    (h : ∀ j, min s t ≤ j → j < max s t → safe f j r) :
    level f r t u ≤ level f r s u + (vertical f r s t : Int) := by
  unfold level vertical
  rcases Nat.le_total t s with le|le
  · have p := major (c:=fun j => f.flux j r) (d:=fun j => f.down j r) le
      (fun j l b => (h j (by omega) (by omega)).1)
    omega
  have p := minor (c:=fun j => f.flux j r) (d:=fun j => f.up j r) le
    (fun j l b => (h j (by omega) (by omega)).2)
  omega

theorem column (le : t ≤ u) (h : ∀ j, t ≤ j → j < u → step f j r) :
    (f.mass u r : Int) + level f (r+1) t u ≤
      (f.mass t r : Int) + level f r t u + (later f r t u : Int) := by
  unfold level later
  induction le with
  | refl => simp [total]
  | @step u hu ih =>
    have le : t ≤ u := hu
    rw [Nat.succ_eq_add_one]
    have z := ih (fun j l b => h j l (by omega))
    have p := h u hu (by omega)
    unfold step at p
    rw [accum,accum,show u+1-t=u-t+1 by omega,total,show t+(u-t)=u by omega]
    omega

#print axioms cost
#print axioms column

end
end BCert.Paths
