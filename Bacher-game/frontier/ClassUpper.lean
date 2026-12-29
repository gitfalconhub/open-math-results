import ClassSplit

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Upper bounds on the fraction of exceptional progressions, valid
for every sufficiently divisible refinement. N is the denominator. -/
def capped (bad : Cell → Prop) (c : Cell) (N t : ℕ) : Prop :=
  ∃ f : ℕ, 0<f ∧ ∀ d : ℕ, 0<d → f ∣ d → N * count bad c d ≤ t*d

def live (bad : Cell → Prop) (c : Cell) : Prop :=
  ∃ B : ℕ, 0<B ∧ ¬ capped bad c B 1

variable {bad : Cell → Prop} {c : Cell} {d N t : ℕ}

theorem common (a : ℕ → ℕ → Prop)
    (h : ∀ j, j<d → ∃ f, 0<f ∧ ∀ v, 0<v → f ∣ v → a j v) :
    ∃ F, 0<F ∧ ∀ v, 0<v → F ∣ v → ∀ j, j<d → a j v := by
  induction d with
  | zero => exact ⟨1,by omega,fun _ _ _ _ hj => by omega⟩
  | succ d ih =>
    obtain ⟨u,hu,b⟩ := ih (fun j e => h j (by omega))
    obtain ⟨f,hf,y⟩ := h d (by omega)
    refine ⟨u*f,Nat.mul_pos hu hf,?_⟩
    intro v hv he j hj
    by_cases e : j=d
    · subst j
      exact y _ hv (dvd_trans (dvd_mul_left _ _) he)
    exact b _ hv (dvd_trans (dvd_mul_right _ _) he) j (by omega)

theorem whole (bad : Cell → Prop) (c : Cell) (N : ℕ) :
    capped bad c N N :=
  ⟨1,by omega,fun d _ _ => Nat.mul_le_mul_left N (number_le _ d)⟩

theorem average (hd : 0<d) (cost : ℕ → ℕ)
    (h : ∀ j, j<d → capped bad (c.child d j) N (cost j))
    (sum : ∑ j ∈ range d, cost j ≤ t*d) : capped bad c N t := by
  obtain ⟨f,hf,a⟩ := common (d:=d)
    (fun j v => N*count bad (c.child d j) v ≤ cost j*v) h
  refine ⟨d*f,Nat.mul_pos hd hf,?_⟩
  rintro w hw ⟨k,rfl⟩
  rw [Nat.mul_assoc] at hw ⊢
  have q : 0<f*k := Nat.pos_of_mul_pos_left hw
  rw [regroup,mul_sum]
  calc
    _ ≤ ∑ j ∈ range d, cost j*(f*k) :=
        sum_le_sum fun j hj => a _ q (dvd_mul_right _ _) j (mem_range.mp hj)
    _ ≤ t*(d*(f*k)) := by
        rw [←sum_mul,←Nat.mul_assoc t]
        exact Nat.mul_le_mul_right _ sum

#print axioms common
#print axioms average
end
end BCert.Cylinder
