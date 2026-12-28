import ChainLong
import CubicWindow

/-!
An alternative supply of starting points when s is too large for the
quadratic estimate. Only the full rows 3 and 4 are needed here.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {a k s j : ℕ}

private theorem wide_scale (above : a*a < 6*s) (high : 1200000*s ≤ a*a*a) :
    200000 < a := by
  by_contra! bad
  have prod := Nat.mul_le_mul_left (a*a) bad
  rw [Nat.mul_comm (a*a) 200000] at prod
  omega

private theorem wider_fit (side : k=3 ∨ k=4)
    (lj : 2≤j) (jk : j≤k) (above : a*a < 6*s)
    (high : 1200000*s ≤ a*a*a) :
    ∃ q : ℕ, windowA a k j ≤ q ∧ q ≤ windowA a k j+1+2*windowN a k ∧
      ((s-k+j)*a-1)/q%2=0 := by
  have huge := wide_scale above high
  have sq : 200000*200000 ≤ a*a := Nat.mul_le_mul huge.le huge.le
  have big : 2*k*(2*k+1) ≤ a := by rcases side with rfl|rfl <;> omega
  have hk : 2 ≤ k := by omega
  obtain ⟨pn,cover,left,right,_⟩ := window_fit hk lj jk big
  have wide : a ≤ windowA a k j := by
    have p : a ≤ (j-1)*a := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right a (by omega : 1≤j-1)
    omega
  let C := (s-k+j)*a-1
  by_cases slow : 6*C ≤ windowA a k j*windowA a k j*windowA a k j
  · have limit : k*k*k*(2*k+1)*(2*k+1)<5185 := by
      rcases side with rfl|rfl <;> decide
    obtain ⟨_,bend⟩ := window_bounds (s:=5185) hk lj jk big limit (by omega)
    have mono : 5185*a-1 ≤ C := by
      unfold C
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right a (by omega)) 1
    exact even_window (by omega) pn slow
      (le_trans bend (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ mono)))
  have size : windowA a k j ≤ 36*windowN a k := by
    have p := Nat.mul_le_mul_right a (by omega : j≤4)
    rcases side with rfl|rfl <;> omega
  have first : 1200000*C ≤ a*a*a*a := by
    have m : C ≤ s*a := le_trans (Nat.sub_le ((s-k+j)*a) 1) (Nat.mul_le_mul_right a (by omega))
    apply le_trans (Nat.mul_le_mul_left _ m)
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ high
  exact cubic_window (C:=C) (by omega) size (by omega)
    (le_trans first (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul wide wide) wide) wide))

theorem highCubic (law : IsPSet L) (side : k=3 ∨ k=4)
    (ev : (s-k)%2=0) (above : a*a < 6*s)
    (high : 1200000*s ≤ a*a*a) :
    ¬Q L (2*a) (k*(2*a)) (s*(2*a)-1) := by
  have huge := wide_scale above high
  have sq : 200000*200000 ≤ a*a := Nat.mul_le_mul huge.le huge.le
  have all (j : ℕ) : ∃ q : ℕ, 2≤j → j≤k →
      windowA a k j ≤ q ∧ q ≤ windowA a k j+1+2*windowN a k ∧
      ((s-k+j)*a-1)/q%2=0 := by
    by_cases lj : 2≤j
    · by_cases jk : j≤k
      · obtain ⟨q,hq⟩ := wider_fit side lj jk above high
        exact ⟨q,fun _ _ => hq⟩
      exact ⟨0,fun _ h => (jk h).elim⟩
    exact ⟨0,fun h => (lj h).elim⟩
  choose q fits using all
  have big : 2*k*(2*k+1)≤a := by rcases side with rfl|rfl <;> omega
  have hk : 2≤k := by omega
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
  have h := highOfFit law (by omega) hk (by omega) ev fit
  rwa [show s-k+k=s by omega] at h

#print axioms highCubic
end BCert.Chain
