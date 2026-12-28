import BlockGate

namespace BCert.Box
open Finset
open scoped Classical
noncomputable section
variable {L : ℕ} {z : Fin L → ℂ}

def AllSigns (v : Fin L → Bool) (z : Fin L → ℂ) :=
  ∀ i, 0 < oriented (v i) (z i)

private theorem oriented_unit (v : Bool) {x : ℂ} (h : ‖x‖=1) :
    -1 ≤ oriented v x ∧ oriented v x ≤ 1 := by
  have a := abs_le.mp ((Complex.abs_im_le_norm x).trans h.le)
  unfold oriented
  split <;> constructor <;> linarith

private theorem cell_bound (v : Fin L → Bool) (n : ℕ) (hz : ∀ i, ‖z i‖=1) (i : Fin L) :
    0 ≤ 1+digitGate v n i z ∧ 1+digitGate v n i z ≤ 2 := by
  obtain ⟨a,b⟩ := oriented_unit (v i) (hz i)
  have e := smooth_range n a b
  unfold digitGate
  constructor <;> linarith

theorem product_le (v : Fin L → Bool) (n : ℕ) (hz : ∀ i, ‖z i‖=1) :
    productGate v n univ z ≤
    (2:ℝ)^L * (if AllSigns v z then 1 else 0) + (2:ℝ)^L * ∑ i, (1-(z i).im^2)^n := by
  have cost (i : Fin L) : 0 ≤ (1-(z i).im^2)^n := by
    have h := Complex.sq_norm (z i)
    rw [hz,Complex.normSq_apply] at h
    exact pow_nonneg (by nlinarith [sq_nonneg (z i).re]) _
  have control := cell_bound v n hz
  have up (s : Finset (Fin L)) : productGate v n s z ≤ (2:ℝ)^L := by
    unfold productGate
    calc
      _ ≤ ∏ _i ∈ s, (2:ℝ) := prod_le_prod
        (fun i _ => (control i).1) (fun i _ => (control i).2)
      _ = (2:ℝ)^s.card := by rw [prod_const]
      _ ≤ (2:ℝ)^L := pow_le_pow_right₀ (by norm_num)
        (by simpa only [Fintype.card_fin] using card_le_univ s)
  split
  · rw [mul_one]
    exact (up _).trans (le_add_of_nonneg_right (mul_nonneg
      (by positivity) (sum_nonneg (fun i _ => cost i))))
  rename_i missing
  obtain ⟨i,off⟩ := not_forall.mp missing
  have b := smooth_nonpos n (oriented_unit (v i) (hz i)).1 (le_of_not_gt off)
  have eq : oriented (v i) (z i)^2 = (z i).im^2 := by
    unfold oriented
    split <;> ring
  rw [eq] at b
  have short : 1+digitGate v n i z ≤ ∑ j, (1-(z j).im^2)^n :=
    b.trans (single_le_sum (f:=fun j => (1-(z j).im^2)^n)
      (fun j _ => cost j) (mem_univ i))
  rw [mul_zero,zero_add,productGate,
    ← prod_erase_mul _ (fun l => 1+digitGate v n l z) (mem_univ i)]
  exact mul_le_mul (up _) short (control i).1 (by positivity)

theorem centered_box_le (v : Fin L → Bool) (n : ℕ) (hz : ∀ i, ‖z i‖=1) :
    centeredBox v n z ≤
      (2:ℝ)^L * (if AllSigns v z then 1 else 0) + (2^L * L * arcMean n - 1) := by
  unfold centeredBox boundary
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [product_le v n hz]

#print axioms product_le
#print axioms centered_box_le
end
end BCert.Box
