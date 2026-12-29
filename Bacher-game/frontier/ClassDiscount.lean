import ClassUpper

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A known subset of cheaper children improves the bound at
its parent, with the exact fractional charge kept in natural numbers. -/
variable {bad : Cell → Prop} {c : Cell} {d N t u b : ℕ}

theorem discount (hd : 0<d) (f : ℕ → Prop)
    (all : ∀ j, j<d → capped bad (c.child d j) N t)
    (cheap : ∀ j, j<d → f j → capped bad (c.child d j) N u)
    (le : u≤t) (price : t*d ≤ b*d+(t-u)*number f d) :
    capped bad c N b := by
  apply average hd (fun j => if f j then u else t)
  · intro j hj
    split
    · exact cheap j hj ‹f j›
    exact all j hj
  have e : (∑ j ∈ range d, if f j then u else t) + (t-u)*number f d = t*d := by
    unfold number
    rw [mul_sum,←sum_add_distrib]
    have ve : (∑ _ ∈ range d, t) = t*d := by simp [Nat.mul_comm]
    refine Eq.trans (sum_congr rfl ?_) ve
    intro j _
    by_cases h : f j
    · simp only [if_pos h,Nat.mul_one]; omega
    simp [h]
  omega

theorem raise_limit (h : capped bad c N t) {s : ℕ} (e : t≤s) :
    capped bad c N s := by
  obtain ⟨f,hf,a⟩ := h
  exact ⟨f,hf,fun v hv hd => (a v hv hd).trans (Nat.mul_le_mul_right _ e)⟩

theorem rescale {B m : ℕ} (hm : 0<m) (h : ¬capped bad c B 1) :
    ¬capped bad c (m*B) m := by
  rintro ⟨f,hf,g⟩
  apply h
  refine ⟨f,hf,?_⟩
  intro v hv hd
  have u := g v hv hd
  rw [Nat.mul_assoc] at u
  rw [one_mul]
  exact Nat.le_of_mul_le_mul_left u hm

#print axioms discount
#print axioms rescale
end
end BCert.Cylinder
