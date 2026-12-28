import BlockForm
import ModeLimit

/-!
Frequency support of a trigonometric polynomial on a finite product
of unit circles. Exponents need to be nonzero as a vector only.
-/
namespace BCert.Box
open Finset
noncomputable section

abbrev VectorTest (L : ℕ) := (Fin L → ℂ) → ℂ

inductive Waves {L : ℕ} (ok : (Fin L → ℤ) → Prop) : VectorTest L → Prop where
  | zero : Waves ok (fun _ => 0)
  | atom {a : Fin L → ℤ} (mem : ok a) : Waves ok (character a)
  | add {f g : VectorTest L} (x : Waves ok f) (y : Waves ok g) :
      Waves ok (fun z => f z + g z)
  | scale {f : VectorTest L} (a : ℂ) (x : Waves ok f) :
      Waves ok (fun z => a * f z)
  | eqOn {f g : VectorTest L} (x : Waves ok f)
      (e : ∀ z, (∀ i, ‖z i‖=1) → f z = g z) : Waves ok g

variable {L : ℕ} {R S D : (Fin L → ℤ) → Prop} {f g : VectorTest L}

theorem character_add (a b : Fin L → ℤ) (z : Fin L → ℂ) (hz : ∀ i, ‖z i‖=1) :
    character (a+b) z = character a z * character b z := by
  unfold character
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  have ne : z i ≠ 0 := fun h => by simpa [h] using hz i
  exact zpow_add₀ ne _ _

namespace Waves
theorem weaken (x : Waves R f) (ok : ∀ a, R a → S a) :
    Waves S f := by
  induction x with
  | zero => exact .zero
  | atom mem => exact .atom (ok _ mem)
  | add _ _ a b => exact .add a b
  | scale a _ ih => exact .scale a ih
  | eqOn _ e ih => exact .eqOn ih e

private theorem atomMul {a : Fin L → ℤ} (y : Waves S g)
    (ok : ∀ b, S b → D (a+b)) :
    Waves D (fun z => character a z * g z) := by
  induction y with
  | zero => simpa only [mul_zero] using (zero (ok:=D))
  | @atom c mem => exact eqOn (atom (ok _ mem)) (character_add _ _)
  | add _ _ l r => exact eqOn (add l r) (by intros;ring)
  | scale c _ ih => exact eqOn (scale c ih) (by intros;ring)
  | eqOn _ e ih => exact eqOn ih (fun z h => by rw [e z h])

theorem mul (x : Waves R f) (y : Waves S g)
    (ok : ∀ a b, R a → S b → D (a+b)) :
    Waves D (fun z => f z * g z) := by
  induction x with
  | zero => simpa only [zero_mul] using (zero (ok:=D))
  | atom mem => exact atomMul y (fun _ h => ok _ _ mem h)
  | add _ _ l r => exact eqOn (add l r) (by intros;ring)
  | scale c _ ih => exact eqOn (scale c ih) (by intros;ring)
  | eqOn _ e ih => exact eqOn ih (fun z h => by rw [e z h])

theorem sum {ι : Type} (s : Finset ι) (h : ι → VectorTest L) (inc : ∀ i ∈ s, Waves R (h i)) :
    Waves R (fun z => ∑ i ∈ s, h i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty];exact zero
  | @insert a s hs ih =>
    simp only [Finset.sum_insert hs]
    exact add (inc _ (mem_insert_self _ _)) (ih (fun i e => inc i (mem_insert_of_mem e)))

end Waves

def monoAt (i : Fin L) (a : ℤ) : Fin L → ℤ := fun j => if j=i then a else 0

theorem character_mono (i : Fin L) (a : ℤ) (z : Fin L → ℂ) :
    character (monoAt i a) z = z i ^ a := by
  unfold character
  rw [prod_eq_single i]
  · simp [monoAt]
  · intro j _ h
    simp [monoAt,h]
  · simp

def Changed (a : Fin L → ℤ) := ∃ i, a i ≠ 0

#print axioms Waves.mul
#print axioms Waves.sum
#print axioms character_mono
end
end BCert.Box
