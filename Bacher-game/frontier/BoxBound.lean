import Semicircle
import PolyGrade
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
Bound a prime-length finite average of a phase whose leading
coefficient has additive order p. Then force a hit in a prescribed
half of the circle by also bounding the second harmonic.
-/
namespace BCert.Box
open Finset ComplexConjugate
open scoped Real
noncomputable section

variable {k p d m : ℕ} [NeZero k] {z : ZMod k} {f : ℕ → ZMod k}

theorem unit (a : ZMod k) : ‖ZMod.stdAddChar a‖ = 1 := by
  rw [ZMod.stdAddChar_apply,Circle.norm_coe]

theorem characterStep (a b : ZMod k) :
    ZMod.stdAddChar (a-b) = ZMod.stdAddChar a * conj (ZMod.stdAddChar b) := by
  rw [AddChar.map_sub_eq_div,div_eq_mul_inv,Complex.inv_eq_conj (unit b)]

theorem linearMean (grade : Grade f 1 z) (nz : z≠0) (kill : (p : ZMod k)*z = 0) :
    pool p 1 (fun t => ZMod.stdAddChar (f t)) = 0 := by
  have ramp (x : ℕ) : f x = (x : ZMod k)*z + f 0 := by
    rw [Grade] at grade
    have g := grade x 0
    rw [Grade] at g
    have a := g 0
    simp only [zero_add,Nat.cast_one,Nat.cast_zero,mul_one,sub_zero] at a
    rw [mul_comm,← a,sub_add_cancel]
  have z1 : ZMod.stdAddChar z ≠ 1 := fun h =>
    nz (ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  have zp : ZMod.stdAddChar z ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,kill,AddChar.map_zero_eq_one]
  have val (x : ℕ) : ZMod.stdAddChar (f x) = ZMod.stdAddChar z ^ x * ZMod.stdAddChar (f 0) := by
    rw [ramp x, AddChar.map_add_eq_mul, ← nsmul_eq_mul,AddChar.map_nsmul_eq_pow]
  rw [funext val,pool,expect_eq_sum_div_card]
  simp only [pool,zero_add,← sum_mul,geom_sum_eq z1,zp,sub_self,zero_div,zero_mul]

def Units (k p : ℕ) := ∀ x y : ℕ, x<p → y<p → x≠y → IsUnit ((x : ZMod k) - y)

omit [NeZero k] in
theorem smallUnit (units : Units k p) (lo : 0<d) (hi : d<p) :
    IsUnit (d : ZMod k) := by simpa using units d 0 hi (by omega) lo.ne'

theorem smallMean (units : Units k p) (lo : 0<d) (hi : d<p)
    (grade : Grade f d z) (nz : z≠0) (kill : (p : ZMod k)*z = 0)
    (pos : 0<m) (large : barrier d m < p) :
    ‖pool p d (fun t => ZMod.stdAddChar (f t))‖ ≤ 1/(m:ℝ) := by
  induction d generalizing f z m with
  | zero => omega
  | succ d ih =>
    by_cases dd : d=0
    · subst d
      rw [linearMean grade nz kill,norm_zero]
      positivity
    rw [barrier] at large
    obtain ⟨ls,lb⟩ := max_lt_iff.mp large
    apply sharpen pos ls
    refine offDiagonal (by omega) d _ (fun t => unit _) (by positivity) ?_
    intro x y xh yh ne
    rw [Grade] at grade
    have g := grade x y
    have u := (smallUnit units (by omega : 0<d+1) hi)
    have v := units x y xh yh ne
    have go := ih (by omega) (by omega) g
      (fun t => nz (u.mul_right_cancel (v.mul_right_cancel (by rw [t,zero_mul,zero_mul]))))
      (by rw [← mul_assoc,← mul_assoc,kill,zero_mul,zero_mul])
      (by positivity : 0<2*m^2) lb
    simp only [characterStep] at go
    exact go

theorem upper_half {a : ZMod k} (im : 0 < (ZMod.stdAddChar a).im) : 2*a.val < k := by
  rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,
      Circle.coe_exp,Complex.exp_ofReal_mul_I_im] at im
  by_contra bad
  have h₁ : (k:ℝ) ≤ 2*a.val := by exact_mod_cast (not_lt.mp bad)
  have h₂ : (a.val:ℝ) < k := by exact_mod_cast a.val_lt
  have kpos : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have p := Real.pi_pos
  have lo : 1 ≤ 2*((a.val:ℝ)/k) := by
    rw [← mul_div_assoc,le_div_iff₀ kpos,one_mul]
    exact h₁
  have hi : (a.val:ℝ)/k≤1 := by rw [div_le_iff₀ kpos,one_mul];exact h₂.le
  have s := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ 2*π*(a.val/k)-π by nlinarith)
    (show 2*π*(a.val/k)-π ≤ π by nlinarith)
  rw [Real.sin_sub_pi] at s
  linarith

theorem hitHalf (units : Units k p) (hp : 2<p) (lo : 0<d) (hi : d<p)
    (grade : Grade f d z) (nz : z≠0) (kill : (p : ZMod k)*z = 0)
    (large : barrier d 4 < p) :
    ∃ t, t≤d*p ∧ 2*(f t).val < k := by
  have a := smallMean units lo hi grade nz kill (by decide : 0<4) large
  have u := smallUnit units (by decide : 0<2) hp
  have nz' : (2 : ZMod k)*z ≠ 0 := by
    push_cast at u
    exact fun e => nz (u.mul_left_cancel (by rw [e,mul_zero]))
  have b := smallMean units lo hi (scale 2 grade) nz'
    (by rw [mul_left_comm,kill,mul_zero]) (by decide : 0<4) large
  norm_num only [Nat.cast_ofNat,two_mul,AddChar.map_add_eq_mul] at a b
  obtain ⟨t,ht,im⟩ := escape (by omega : 0<p) (fun x => ZMod.stdAddChar (f x))
    (fun _ => unit _) a b
  exact ⟨t,ht,upper_half im⟩

#print axioms linearMean
#print axioms smallMean
#print axioms hitHalf
end
end BCert.Box
