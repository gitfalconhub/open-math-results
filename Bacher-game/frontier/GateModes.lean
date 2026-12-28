import Modes
import SmoothGate

namespace BCert.Box
open ComplexConjugate
noncomputable section

def LeftOdd (a b : ℤ) := a%2=1 ∧ b=0
def LeftEven (a b : ℤ) := a%2=0 ∧ b=0

def firstGate (n : ℕ) (z _w : ℂ) := (↑(smooth n z.im) : ℂ)

theorem gate_spectrum (n : ℕ) : Modes LeftOdd (firstGate n) := by
  induction n with
  | zero =>
    have u : Modes LeftOdd (fun z w => z^(1:ℤ) * w^(0:ℤ)) := .atom (by unfold LeftOdd; decide)
    have v : Modes LeftOdd (fun z w => z^(-1:ℤ) * w^(0:ℤ)) := .atom (by unfold LeftOdd; decide)
    refine (Modes.scale (-Complex.I/2) (u.add (.scale (-1) v))).eqOn ?_
    intro z w hz _
    simp only [firstGate,smooth,zpow_zero,mul_one,zpow_neg,zpow_one,Complex.inv_eq_conj hz]
    apply Complex.ext <;> simp [div_eq_mul_inv,Complex.mul_re,Complex.mul_im]
    ring
  | succ n ih =>
    have sq : Modes LeftEven (fun z w => firstGate n z w * firstGate n z w) :=
      ih.mul ih (by unfold LeftOdd LeftEven;intros;omega)
    have cu : Modes LeftOdd (fun z w => firstGate n z w * firstGate n z w * firstGate n z w) :=
      sq.mul ih (by unfold LeftOdd LeftEven;intros;omega)
    refine ((Modes.scale (3/2) ih).add (.scale (-1/2) cu)).eqOn ?_
    intro z w _ _
    simp only [firstGate,smooth,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
    ring

def jointGate (n : ℕ) (z w : ℂ) : ℝ :=
  (1+smooth n z.im)*(1+smooth n w.im) - 1

theorem joint_spectrum (n : ℕ) :
    Modes Nonzero (fun z w => (↑(jointGate n z w) : ℂ)) := by
  have x := gate_spectrum n
  have y := x.swap
  have l : Modes Nonzero (firstGate n) :=
    x.weaken (by unfold LeftOdd Nonzero;intros;omega)
  have r : Modes Nonzero (fun z w => firstGate n w z) :=
    y.weaken (by unfold LeftOdd Nonzero;intros;omega)
  have pair : Modes Nonzero (fun z w => firstGate n z w * firstGate n w z) :=
    x.mul y (by unfold LeftOdd Nonzero;intros;omega)
  refine ((l.add r).add pair).eqOn ?_
  intro z w _ _
  simp only [jointGate,firstGate,Complex.ofReal_sub,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_one]
  ring

#print axioms gate_spectrum
#print axioms joint_spectrum
end
end BCert.Box
