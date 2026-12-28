import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring.Basic

/-!
Iterated differences of a polynomial sequence over a commutative ring.
No cancellation or division by a factorial is required.
-/
namespace BCert.Box

variable {R : Type} [CommRing R]

/-- A sequence of grade d has the stated leading coefficient after taking
differences, with the degree factor and the signed step retained. -/
def Grade (f : ℕ → R) : ℕ → R → Prop
  | 0, c => ∀ n, f n = c
  | d+1, c => ∀ x y : ℕ,
      Grade (fun n => f (n+x) - f (n+y)) d (c * (↑(d+1) : R) * ((x : R) - (y : R)))

variable {f g : ℕ → R} {d : ℕ} {z v : R}

private theorem regrade (h : Grade f d z) (hf : ∀ n, f n = g n) (hz : z = v) :
    Grade g d v := by
  rw [← funext hf, ← hz]
  exact h

theorem scale (b : R) (h : Grade f d z) : Grade (fun n => b * f n) d (b*z) := by
  induction d generalizing f z with
  | zero =>
    rw [Grade] at h ⊢
    intro n
    rw [h]
  | succ d ih =>
    rw [Grade] at h ⊢
    intro x y
    apply regrade (ih (h x y))
    · intro n
      exact mul_sub b _ _
    · ring1

private theorem gradeSum (h : Grade f d z) (k : Grade g d v) :
    Grade (fun n => f n + g n) d (z + v) := by
  induction d generalizing f z g v with
  | zero =>
    rw [Grade] at h k ⊢
    intro n
    rw [h, k]
  | succ d ih =>
    rw [Grade] at h k ⊢
    intro x y
    apply regrade (ih (h x y) (k x y))
    · intro n
      ring1
    · ring1

private theorem gradeShift (r : ℕ) (h : Grade f d z) :
    Grade (fun n => f (n+r)) d z := by
  induction d generalizing f z with
  | zero =>
    rw [Grade] at h ⊢
    exact fun n => h (n+r)
  | succ d ih =>
    rw [Grade] at h ⊢
    intro x y
    apply regrade (ih (h x y))
    · intro n
      rw [Nat.add_right_comm n r x, Nat.add_right_comm n r y]
    · rfl

private theorem gradeConstAdd (b : R) (h : Grade f (d+1) z) :
    Grade (fun n => b + f n) (d+1) z := by
  rw [Grade] at h ⊢
  intro x y
  apply regrade (h x y)
  · intro n
    ring1
  · rfl

/-- Multiplication by the index raises the grade by one. -/
theorem gradeIndex (h : Grade f d z) :
    Grade (fun n => (n : R) * f n) (d+1) z := by
  induction d generalizing f z with
  | zero =>
    rw [Grade] at h
    change Grade _ (Nat.succ 0) z
    rw [Grade]
    intro x y
    rw [Grade]
    intro n
    simp only [h, Nat.cast_add, Nat.cast_zero, Nat.cast_one]
    ring1
  | succ d ih =>
    have old := h
    rw [Grade] at h
    change Grade _ (Nat.succ (Nat.succ d)) z
    rw [Grade]
    intro x y
    apply regrade (gradeSum (ih (h x y))
      (gradeSum (scale (x : R) (gradeShift x old)) (scale (-(y : R)) (gradeShift y old))))
    · intro n
      simp only [Nat.cast_add]
      ring1
    · simp only [Nat.cast_add, Nat.cast_one]
      ring1

/-- Horner evaluation of b times the finite geometric series of ratio r*n. -/
def horner (b r : R) : ℕ → ℕ → R
  | 0, _ => b
  | d+1, n => b + r * ((n : R) * horner b r d n)

theorem gradeHorner (b r : R) (d : ℕ) : Grade (horner b r d) d (r^d*b) := by
  induction d with
  | zero =>
    rw [Grade]
    intro n
    simp [horner]
  | succ d ih =>
    apply regrade (gradeConstAdd b (scale r (gradeIndex ih)))
    · intro n
      rw [horner]
    · rw [pow_succ]
      ring1

private theorem hornerProduct (b r a : R) (n d : ℕ)
    (hab : a*b = 1-r*(n : R)) :
    a * horner b r d n = 1-(r*(n : R))^(d+1) := by
  induction d with
  | zero =>
    rw [horner, pow_one]
    exact hab
  | succ d ih =>
    calc
      _ = a*b + r*(n : R)*(a * horner b r d n) := by rw [horner]; ring1
      _ = _ := by rw [hab, ih, pow_succ _ (d+1)]; ring1

theorem reciprocal {k : ℕ} [NeZero k] (d : ℕ) (a b c : ZMod k)
    (hab : a*b = 1) (hc : c^(d+1) = 0) :
    Grade (fun n => (a+c*(n : ZMod k))⁻¹) d ((-c*b)^d*b) := by
  apply regrade (gradeHorner b (-c*b) d)
  · intro n
    apply Eq.symm
    apply ZMod.inv_eq_of_mul_eq_one
    have mul : (a+c*(n : ZMod k))*b = 1-(-c*b)*(n : ZMod k) := by
      rw [add_mul, hab]
      ring1
    rw [hornerProduct b (-c*b) _ n d mul]
    rw [show (-c*b)*(n : ZMod k) = c * (-(b*(n : ZMod k))) by ring1,
      mul_pow, hc, zero_mul, sub_zero]
  · rfl

#print axioms scale
#print axioms gradeIndex
#print axioms gradeHorner
#print axioms reciprocal

end BCert.Box
