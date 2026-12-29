import PinFactors

/-! The cost bound is uniform in the initial search point X. -/
namespace BCert.Row12.Falling.Grid
variable {a b d n r k M R D m i : ℕ}

theorem square_cost (n : ℕ) : (2*n+20)^2 ≤ (2:ℕ)^40 * 16^n := by
  have le : 2*n+20 ≤ 2^(2*n+20) := Nat.le_of_lt Nat.lt_two_pow_self
  calc
    _ ≤ (2^(2*n+20))^2 := Nat.pow_le_pow_left le _
    _ = _ := by
      rw [←pow_mul, show (2*n+20)*2 = 40+4*n by omega,pow_add,pow_mul]
      rfl

theorem cost (M b R D : ℕ) :
    ∃ A C : ℕ, 2≤A ∧ 2≤C ∧ ∀ m : ℕ, let n := R+D*m
      (2*n+20)^2+b+4*M*joint M n ≤ A*C^m := by
  obtain ⟨c,hc,g⟩ := uniform
  let B := c+16
  let J := 2^40+b+4*M
  refine ⟨J*B^R+2,B^D+2,by omega,by omega,?_⟩
  intro m
  let n := R+D*m
  have q : 1≤B^n := Nat.one_le_pow n B (by unfold B;omega)
  have b1 : b≤b*B^n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left b q
  have b2 : (2*n+20)^2 ≤ 2^40*B^n := le_trans (square_cost n)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold B;omega) n))
  have b3 : 4*M*joint M n ≤ 4*M*B^n := Nat.mul_le_mul_left _
    (le_trans (g M n) (Nat.pow_le_pow_left (by unfold B;omega) n))
  calc
    _ ≤ 2^40*B^n + b*B^n + 4*M*B^n := Nat.add_le_add (Nat.add_le_add b2 b1) b3
    _ = J*B^R*(B^D)^m := by unfold J n;rw [pow_add,pow_mul];ring
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

#print axioms square_cost
#print axioms cost

end BCert.Row12.Falling.Grid
