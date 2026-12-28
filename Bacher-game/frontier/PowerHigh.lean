import ChainLong
import PolyWindow

/-!
Any fixed middle ratio and polynomial upper bound. Above the quadratic
regime we produce a fitted family by using higher finite differences.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {a x k e s j W D : ℕ}

def Covers (W e D : ℕ) : Prop :=
  ∀ {C u n : ℕ}, 0 < u → u ≤ W*n → u^3 ≤ 6*C → D*C ≤ u^(e+3) →
    ∃ q : ℕ, u ≤ q ∧ q ≤ u+n ∧ (C/q)%2=0

private theorem under_cap (wide : D*2^e ≤ a)
    (pa : 0<a) (le : a≤x) (sk : j≤k) (ks : k ≤ s) (ps : s≤(2*a)^e) :
    D*((s-k+j)*a-1) ≤ x^(e+3) := by
  have mono : (s-k+j)*a-1 ≤ (2*a)^e*a :=
    le_trans (Nat.sub_le ((s-k+j)*a) 1) (Nat.mul_le_mul_right a (by omega))
  calc
    _ ≤ D*((2*a)^e*a) := Nat.mul_le_mul_left _ mono
    _ = (D*2^e)*(a^e*a) := by rw [mul_pow];ring
    _ ≤ a*(a^e*a) := Nat.mul_le_mul_right _ wide
    _ = a^(e+2) := by ring
    _ ≤ a^(e+3) := Nat.pow_le_pow_right pa (by omega)
    _ ≤ x^(e+3) := Nat.pow_le_pow_left le _

private theorem fit_at_power (hk : 2≤k) (lj : 2≤j) (jk : j≤k)
    (cover : Covers W e D) (room : k*(2*k+1)≤W) (wide : D*2^e ≤ a)
    (big : 2*k*(2*k+1) ≤ a) (low : margin k+k ≤ s)
    (large : 6*(margin k+1)≤a*a) (ps : s≤(2*a)^e) :
    ∃ q : ℕ, windowA a k j ≤ q ∧ q ≤ windowA a k j+1+2*windowN a k ∧
      ((s-k+j)*a-1)/q%2=0 := by
  have pa : 0<a := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) big
  obtain ⟨pn,width,left,right,_⟩ := window_fit hk lj jk big
  have ua : a ≤ windowA a k j := by
    have p : a ≤ (j-1)*a := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (by omega : 1≤j-1)
    omega
  let C := (s-k+j)*a-1
  by_cases slow : 6*C ≤ windowA a k j*windowA a k j*windowA a k j
  · obtain ⟨_,bend⟩ := window_bounds (s:=margin k+1) hk lj jk big
      (by unfold margin;omega) large
    have mono : (margin k+1)*a-1 ≤ C := by
      unfold C
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right a (by omega)) 1
    exact even_window (by omega) pn slow
      (le_trans bend (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ mono)))
  have spread : windowA a k j ≤ W*windowN a k := by
    calc
      _ ≤ j*a := by omega
      _ ≤ k*a := Nat.mul_le_mul_right a jk
      _ ≤ k*((2*k+1)*windowN a k) := Nat.mul_le_mul_left _ width
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ room
  obtain ⟨q,lo,hi,hit⟩ := cover (by omega) spread
    (by rw [pow_succ,sq];omega : windowA a k j ^ 3 ≤ 6*C)
    (under_cap wide pa ua jk (by omega) ps)
  exact ⟨q,lo,by omega,hit⟩

theorem highPolynomial (law : IsPSet L) (hk : 2≤k)
    (cover : Covers W e D) (room : k*(2*k+1)≤W) (wide : D*2^e ≤ a)
    (big : 2*k*(2*k+1) ≤ a) (low : margin k+k ≤ s)
    (large : 6*(margin k+1)≤a*a) (ps : s≤(2*a)^e)
    (twice : 2*k ≤ s) (ev : (s-k)%2=0) :
    ¬Q L (2*a) (k*(2*a)) (s*(2*a)-1) := by
  have pa : 0<a := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) big
  have all (j : ℕ) : ∃ q : ℕ, 2≤j → j≤k →
      windowA a k j ≤ q ∧ q ≤ windowA a k j+1+2*windowN a k ∧
      ((s-k+j)*a-1)/q%2=0 := by
    by_cases lj : 2≤j
    · by_cases jk : j≤k
      · obtain ⟨q,hq⟩ := fit_at_power hk lj jk cover room wide big low large ps
        exact ⟨q,fun _ _ => hq⟩
      exact ⟨0,fun _ h => (jk h).elim⟩
    exact ⟨0,fun h => (lj h).elim⟩
  choose q fits using all
  have fit : Fitted a k (s-k) := by
    refine ⟨q,?_,?_⟩
    · intro j lj jk
      obtain ⟨_,_,left,right,_⟩ := window_fit hk lj jk big
      obtain ⟨lo,hi,hit⟩ := fits j lj jk
      exact ⟨by omega,by omega,hit⟩
    · intro j lj jk
      obtain ⟨_,_,_,_,edge⟩ := window_fit hk lj jk.le big
      have hi := (fits j lj jk.le).2.1
      have lo := (fits (j+1) (by omega) (by omega)).1
      omega
  have h := highOfFit law pa hk (by omega) ev fit
  rwa [show s-k+k=s by omega] at h

#print axioms highPolynomial
end BCert.Chain
