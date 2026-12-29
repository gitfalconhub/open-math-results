import PathFlux

/-! Nonuniform starting times. The path enters and leaves at the
terminal level. Values at earlier levels can be replaced individually
by any upper witnesses, including a test that only reads another row. -/
namespace BCert.Paths
open BCert.Window (total)
noncomputable section

variable {f : Meter} {a n u l : Nat} {p b : Nat → Nat}

def piece (f : Meter) (u : Nat) (p b : Nat → Nat) (r : Nat) :=
  vertical f r (p r) (p (r+1)) + b r + later f r (p (r+1)) u

def price (f : Meter) (u a n : Nat) (p b : Nat → Nat) :=
  total (piece f u p b) a n + vertical f (a+n) (p (a+n)) u

theorem partial_sum (times : ∀ r, a ≤ r → r ≤ a+n → l ≤ p r ∧ p r ≤ u)
    (bound : ∀ r, a ≤ r → r < a+n → f.mass (p (r+1)) r ≤ b r)
    (flow : ∀ j r, l ≤ j → j < u → a ≤ r → r < a+n → step f j r)
    (free : ∀ j r, l ≤ j → j < u → a ≤ r → r < a+n → safe f j r) :
    (total (f.mass u) a n : Int) + level f (a+n) (p (a+n)) u ≤
       (total (piece f u p b) a n : Int) + level f a (p a) u := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have rec0 := ih (fun r h g => times r h (by omega))
      (fun r h g => bound r h (by omega))
      (fun j r hj b h g => flow j r hj b h (by omega))
      (fun j r hj b h g => free j r hj b h (by omega))
    obtain ⟨lo,hi⟩ := times (a+n) (by omega) (by omega)
    obtain ⟨lo',hi'⟩ := times (a+n+1) (by omega) (by omega)
    have h := bound (a+n) (by omega) (by omega)
    have v := cost (s:=p (a+n)) (t:=p (a+n+1)) u
      (fun j x y => free j (a+n) (by omega) (by omega) (by omega) (by omega))
    have e := column hi'
      (fun j x y => flow j (a+n) (by omega) y (by omega) (by omega))
    rw [total,total,show a+n.succ = a+n+1 by omega,piece]
    omega

theorem path (start : p a=u)
    (times : ∀ r, a ≤ r → r ≤ a+n → l ≤ p r ∧ p r ≤ u)
    (bound : ∀ r, a ≤ r → r < a+n → f.mass (p (r+1)) r ≤ b r)
    (flow : ∀ j r, l ≤ j → j < u → a ≤ r → r < a+n → step f j r)
    (free : ∀ j r, l ≤ j → j < u → a ≤ r → r ≤ a+n → safe f j r) :
    total (f.mass u) a n ≤ price f u a n p b := by
  have z := partial_sum times bound flow
    (fun j r x y a h => free j r x y a (Nat.le_of_lt h))
  have e := times (a+n) (by omega) (by omega)
  have v := cost (s:=p (a+n)) (t:=u) u
    (fun j x y => free j (a+n) (by omega) (by omega) (by omega) (by omega))
  rw [start] at z
  have same (r : Nat) : level f r u u = 0 := by simp [level]
  rw [same] at v
  rw [same a] at z
  unfold price
  omega

#print axioms partial_sum
#print axioms path

end
end BCert.Paths
