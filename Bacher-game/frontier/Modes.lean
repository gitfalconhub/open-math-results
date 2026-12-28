import DigitPool

/-!
Finite linear combinations of two-variable characters, allowing
equalities valid on the two unit circles.
-/
namespace BCert.Box
open Finset
noncomputable section

abbrev Test := ℂ → ℂ → ℂ

inductive Modes (ok : ℤ → ℤ → Prop) : Test → Prop where
  | zero : Modes ok (fun _ _ => 0)
  | atom {a b : ℤ} (mem : ok a b) : Modes ok (fun z w => z^a * w^b)
  | add {f g : Test} (x : Modes ok f) (y : Modes ok g) :
      Modes ok (fun z w => f z w + g z w)
  | scale {f : Test} (a : ℂ) (x : Modes ok f) :
      Modes ok (fun z w => a * f z w)
  | eqOn {f g : Test} (x : Modes ok f)
      (e : ∀ z w, ‖z‖=1 → ‖w‖=1 → f z w = g z w) : Modes ok g

namespace Modes
variable {R S D : ℤ → ℤ → Prop} {f g : Test}

theorem weaken (x : Modes R f) (ok : ∀ a b, R a b → S a b) :
    Modes S f := by
  induction x with
  | zero => exact .zero
  | atom mem => exact .atom (ok _ _ mem)
  | add _ _ a b => exact .add a b
  | scale a _ ih => exact .scale a ih
  | eqOn _ e ih => exact .eqOn ih e

private theorem atomMul {a b : ℤ} (y : Modes S g)
    (ok : ∀ c d, S c d → D (a+c) (b+d)) :
    Modes D (fun z w => z^a * w^b * g z w) := by
  induction y with
  | zero => simpa only [mul_zero] using (zero (ok:=D))
  | @atom c d mem =>
    refine eqOn (atom (ok c d mem)) ?_
    intro z w hz hw
    have nz : z ≠ 0 := fun e => by simp [e] at hz
    have nw : w ≠ 0 := fun e => by simp [e] at hw
    rw [zpow_add₀ nz,zpow_add₀ nw]
    ring
  | add _ _ l r => exact eqOn (add l r) (by intros;ring)
  | scale c _ ih => exact eqOn (scale c ih) (by intros;ring)
  | eqOn _ e ih => exact eqOn ih (fun z w h k => by rw [e z w h k])

theorem mul (x : Modes R f) (y : Modes S g)
    (ok : ∀ a b c d, R a b → S c d → D (a+c) (b+d)) :
    Modes D (fun z w => f z w * g z w) := by
  induction x with
  | zero => simpa only [zero_mul] using (zero (ok:=D))
  | atom mem => exact atomMul y (fun _ _ h => ok _ _ _ _ mem h)
  | add _ _ l r => exact eqOn (add l r) (by intros;ring)
  | scale c _ ih => exact eqOn (scale c ih) (by intros;ring)
  | eqOn _ e ih => exact eqOn ih (fun z w h k => by rw [e z w h k])

theorem sum {ι : Type} (s : Finset ι) (h : ι → Test) (inc : ∀ i ∈ s, Modes R (h i)) :
    Modes R (fun z w => ∑ i ∈ s, h i z w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact zero
  | @insert a s hs ih =>
    simp only [Finset.sum_insert hs]
    exact add (inc _ (mem_insert_self _ _)) (ih (fun i e => inc i (mem_insert_of_mem e)))

theorem swap (x : Modes R f) :
    Modes (fun a b => R b a) (fun z w => f w z) := by
  induction x with
  | zero => exact zero
  | @atom a b mem =>
    refine eqOn (atom (a:=b) (b:=a) mem) ?_
    intros
    exact mul_comm _ _
  | add _ _ a b => exact add a b
  | scale a _ ih => exact scale a ih
  | eqOn _ e ih => exact eqOn ih (fun z w hz hw => e w z hw hz)

end Modes

def Nonzero (a b : ℤ) := a ≠ 0 ∨ b ≠ 0

#print axioms Modes.mul
#print axioms Modes.sum
#print axioms Modes.swap
end
end BCert.Box
