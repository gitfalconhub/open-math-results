import ChainLong

/-!
One sixth of the interval width per active row suffices at d ≥ 252
and a ≥ d+k. Take the first denominator after an odd quotient block.
-/
namespace BCert.Chain

private theorem drop_once {a n p C : ℕ} (width : a ≤ 7*n)
    (lo : a ≤ p) (hi : p ≤ 6*a) (pa : 0<a)
    (lb : 252*a ≤ C) (ub : C ≤ a*a) :
    ∃ q : ℕ, p ≤ q ∧ q ≤ p+n ∧ C/q%2=0 := by
  let r := C/p
  by_cases even : r%2=0
  · exact ⟨p,le_rfl,by omega,even⟩
  have pp : 0<p := by omega
  have low : 42 ≤ r := (Nat.le_div_iff_mul_le pp).mpr (by omega)
  have rp : r*p ≤ C := Nat.div_mul_le_self _ _
  have small : r ≤ a := by
    apply Nat.le_of_mul_le_mul_right _ pp
    exact le_trans rp (le_trans ub (Nat.mul_le_mul_left a lo))
  let q:=C/r+1
  have pr : 0 < r := by omega
  have rise := (Nat.le_div_iff_mul_le pr).mpr (by rwa [Nat.mul_comm p r] : p*r ≤ C)
  have pq : 0<q := by unfold q;omega
  have room : p ≤ r*n := by
    have st := Nat.mul_le_mul_right n low
    omega
  have gap : C < r*(p+n) := by
    have h : C < (r+1)*p := by
      rw [Nat.mul_comm (r+1)]
      exact Nat.lt_mul_div_succ _ pp
    rw [Nat.succ_mul] at h
    rw [Nat.mul_add]
    omega
  have stop := (Nat.div_lt_iff_lt_mul pr).mpr
    (show C < (p+n)*r by rwa [Nat.mul_comm (p+n)])
  have upper := (Nat.div_lt_iff_lt_mul pq).mpr
    (show C < r*q from Nat.lt_mul_div_succ _ pr)
  have lower : r-1 ≤ C/q := by
    apply (Nat.le_div_iff_mul_le pq).mpr
    have base : r*(C/r) ≤ C := Nat.mul_div_le _ _
    have eq : (r-1)*q+q=r*q := by rw [← Nat.succ_mul,show (r-1).succ=r by omega]
    have step : r*q=r*(C/r)+r := Nat.mul_succ _ _
    omega
  exact ⟨q,by omega,by omega,by omega⟩

theorem middleFit {a k d : ℕ} (hk : k ≤ 6) (lb : 252 ≤ d)
    (width : d+k ≤ a) : Fitted a k d := by
  let n := a/6
  let p (j : ℕ) := (j-1)*a+1+(j-2)*n
  have holds (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ k) :
      (j-1)*a < p j ∧ p j+n < j*a ∧ a ≤ p j ∧ p j ≤ 6*a := by
    have lhs : a ≤ (j-1)*a := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (by omega : 1≤j-1)
    have rhs := Nat.mul_le_mul_right a (by omega : j≤6)
    have el := Nat.mul_le_mul_right n (by omega : j-2≤4)
    have diff : (j-1)*a+a=j*a := by rw [←Nat.succ_mul,show (j-1).succ=j by omega]
    have fit : 5*n+1 < a := by unfold n;omega
    unfold p
    omega
  have all (j : ℕ) : ∃ q : ℕ, 2≤j → j≤k →
      p j ≤ q ∧ q ≤ p j+n ∧ ((d+j)*a-1)/q%2=0 := by
    by_cases lo : 2≤j
    · by_cases hi : j≤k
      · obtain ⟨_,_,left,right⟩ := holds j lo hi
        have l := Nat.mul_le_mul_right a (by omega : 253≤d+j)
        have r := Nat.mul_le_mul_right a (by omega : d+j≤a)
        obtain ⟨q,hq⟩ := drop_once (C:=(d+j)*a-1) (n:=n) (by unfold n;omega)
          left right (by omega) (by omega) (by omega)
        exact ⟨q,fun _ _ => hq⟩
      exact ⟨0,fun _ h => (hi h).elim⟩
    exact ⟨0,fun h => (lo h).elim⟩
  choose q fits using all
  refine ⟨q,?_,?_⟩
  · intro j lo hi
    obtain ⟨l,r,_⟩ := holds j lo hi
    obtain ⟨m,u,even⟩ := fits j lo hi
    exact ⟨by omega,by omega,even⟩
  · intro j lo hi
    have end₁ := (fits j lo hi.le).2.1
    have start₂ := (fits (j+1) (by omega) (by omega)).1
    have eq : p j+n+a=p (j+1) := by
      unfold p
      rw [show j+1-1=(j-1)+1 by omega,show j+1-2=(j-2)+1 by omega,
        Nat.succ_mul,Nat.succ_mul]
      omega
    omega

#print axioms middleFit
end BCert.Chain
