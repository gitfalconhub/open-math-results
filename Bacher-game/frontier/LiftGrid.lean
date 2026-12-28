import ChainLong

/-! Rounding a small grid upward preserves its certificate at a large scale. -/
namespace BCert.Chain
variable {a k d j b : ℕ}

private theorem up_parity (pa : 13*(d+k) ≤ a)
    (jlo : 2 ≤ j) (jhi : j ≤ k) (big : 13 ≤ b)
    (ok : ((d+j)*13-1)/b%2=0) :
    ((d+j)*a-1)/((b*a+12)/13)%2=0 := by
  let r := ((d+j)*13-1)/b
  let q := (b*a+12)/13
  have mult : r*b ≤ (d+j)*13-1 := Nat.div_mul_le_self _ _
  have high : (d+j)*13-1 < b*(r+1) := Nat.lt_mul_div_succ _ (by omega)
  have lr : r < d+j := by
    have h := Nat.mul_le_mul_left r big
    omega
  have floor : 13*q ≤ b*a+12 := by unfold q;omega
  have ceil : b*a ≤ 13*q := by unfold q;omega
  have prod := Nat.mul_le_mul_right a big
  have pq : 0 < q := by omega
  have front : r*q < (d+j)*a := by
    have one : r*b+1 ≤ (d+j)*13 := by omega
    have step := Nat.mul_le_mul_right a one
    have f := Nat.mul_le_mul_left r floor
    have room : 12*r < a := by omega
    linarith only [step,f,room]
  have back : (d+j)*a ≤ (r+1)*q := by
    have one : (d+j)*13 ≤ b*(r+1) := by omega
    have step := Nat.mul_le_mul_right a one
    have f := Nat.mul_le_mul_left (r+1) ceil
    linarith only [step,f]
  have ge := (Nat.le_div_iff_mul_le pq).mpr (by omega : r*q ≤ (d+j)*a-1)
  have lt := (Nat.div_lt_iff_lt_mul pq).mpr (by omega : (d+j)*a-1 < (r+1)*q)
  change ((d+j)*a-1)/q%2=0
  rw [show ((d+j)*a-1)/q=r by omega]
  exact ok

theorem liftGrid (hk : 2 ≤ k) (pa : 13*(d+k) ≤ a) (small : Fitted 13 k d) :
    Fitted a k d := by
  obtain ⟨b,ok,step⟩ := small
  refine ⟨fun i => (b i*a+12)/13,?_,?_⟩
  · intro j lo hi
    obtain ⟨left,right,even⟩ := ok j lo hi
    have big : 13 ≤ b j := by omega
    have left0 : (j-1)*13+1 ≤ b j := left
    have right0 : b j+1 ≤ j*13 := right
    have l := Nat.mul_le_mul_right a left0
    have r := Nat.mul_le_mul_right a right0
    rw [Nat.add_mul,one_mul,Nat.mul_right_comm (j-1) 13] at l
    rw [Nat.add_mul,one_mul,Nat.mul_right_comm j 13] at r
    dsimp only
    exact ⟨by omega,by omega,up_parity pa lo hi big even⟩
  · intro j lo hi
    have mul := Nat.mul_le_mul_right a (step j lo hi)
    rw [Nat.add_mul] at mul
    dsimp only
    omega

#print axioms liftGrid
end BCert.Chain
