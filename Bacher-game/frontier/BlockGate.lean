import Coordinates
import BlockLimit

namespace BCert.Box
open Finset
noncomputable section
variable {L : ℕ} {s : Finset (Fin L)}

theorem independentModes {a b : Fin L → ℤ} {i : Fin L} (hi : i ∉ s)
    (x : LocalMode {i} a) (y : LocalMode s b) : LocalMode (insert i s) (a+b) := by
  obtain ⟨⟨j,nz⟩,sub⟩ := x
  have e : j=i := by
    by_contra h
    exact nz (sub j (by simpa only [mem_singleton] using h))
  subst j
  refine ⟨⟨i,by simp [y.2 _ hi,nz]⟩,?_⟩
  intro u hu
  have uv := mt mem_insert_of_mem hu
  have un : u ≠ i := fun h => hu (h.symm ▸ mem_insert_self i s)
  simp [sub u (by simpa using un),y.2 u uv]

def productGate (v : Fin L → Bool) (n : ℕ) (s : Finset (Fin L)) (z : Fin L → ℂ) : ℝ :=
  ∏ i ∈ s, (1+digitGate v n i z)

theorem product_spectrum (v : Fin L → Bool) (n : ℕ) (s : Finset (Fin L)) :
    Waves (LocalMode s) (fun z => (↑(productGate v n s z) : ℂ) - 1) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [productGate,prod_empty,Complex.ofReal_one,sub_self]
    exact .zero
  | @insert i s hi ih =>
    have x := one_coordinate v n i
    have l := x.weaken (S:=LocalMode (insert i s)) (fun _ h =>
      h.grow (by simp))
    have r := ih.weaken (S:=LocalMode (insert i s)) (fun _ h =>
      h.grow (subset_insert _ _))
    have xy := x.mul ih (fun _ _ h k => independentModes hi h k)
    refine ((l.add r).add xy).eqOn ?_
    intro z _
    simp only [productGate,prod_insert hi,Complex.ofReal_mul,Complex.ofReal_add,
      Complex.ofReal_one]
    ring

def centeredBox (v : Fin L → Bool) (n : ℕ) (z : Fin L → ℂ) : ℝ :=
  (productGate v n univ z - 1) - 2^L * ∑ i, boundary n (z i)

theorem product_tiny (v : Fin L → Bool) (n : ℕ) (hl : 2 ≤ L) :
    Fades (L:=L) (fun z => (↑(centeredBox v n z) : ℂ)) := by
  apply Waves.fades
  have g := (product_spectrum v n univ).weaken (S:=Changed) (fun _ h => h.1)
  refine (g.add (.scale (-(2:ℂ)^L) (boundary_sum n hl))).eqOn ?_
  intro z _
  simp only [centeredBox,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_one]
  ring

#print axioms product_spectrum
#print axioms product_tiny
end
end BCert.Box
