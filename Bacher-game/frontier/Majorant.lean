import Mathlib

/-!
For a twelve-step difference of C/x, use the decreasing majorant
M(x) = 288 C / x³. Find an 85-point window just above an even level.
-/
namespace BCert.Chain

def majorant (C x : ℕ) : ℚ := 288 * (C : ℚ) / (x : ℚ)^3

private theorem fast_drop {C x n : ℕ} (pos : 0 < x)
    (width : x ≤ 36*n) (fast : x*x*x ≤ 6*C) :
    majorant C (x+n) + 3 ≤ majorant C x := by
  have px : (0:ℚ) < x := by exact_mod_cast pos
  have nn : (x : ℚ) ≤ 36*n := by exact_mod_cast width
  have floorC : (x : ℚ)*x*x ≤ 6*C := by exact_mod_cast fast
  have start : 48 ≤ majorant C x := by
    unfold majorant
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [floorC]
  have stretch : 37*(x : ℚ) ≤ 36*((x : ℚ)+n) := by linarith only [nn]
  have powers := pow_le_pow_left₀ (by positivity) stretch 3
  have rel : 16*majorant C (x+n) ≤ 15*majorant C x := by
    have rat : 16*(x : ℚ)^3 ≤ 15*((x : ℚ)+n)^3 := by
      linarith only [powers,show 0 ≤ (x : ℚ)^3 by positivity]
    have p : 0 < (x : ℚ) + n := by positivity
    unfold majorant
    push_cast
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left rat (show 0 ≤ (C : ℚ) by positivity)]
  linarith only [rel,start]

private theorem slow_drop {C x : ℕ} (pos : 6000 ≤ x)
    (slow : 1200000*C ≤ x*x*x*x) :
    majorant C x ≤ majorant C (x+85) + 1/12 := by
  have base : (6000:ℚ) ≤ x := by exact_mod_cast pos
  have px : (0:ℚ) < x := by linarith only [base]
  have hi : 1200000 * (C : ℚ) ≤ (x : ℚ)*x*x*x := by exact_mod_cast slow
  have cub : ((x : ℚ)+85)^3 ≤ (x : ℚ)^3+300*(x : ℚ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right base px.le,base]
  have comp : (x : ℚ)^3 ≤ ((x : ℚ)+85)^3 := by
    exact pow_le_pow_left₀ px.le (by linarith) 3
  have prod := mul_le_mul_of_nonneg_left cub (show (0:ℚ) ≤ C by positivity)
  have hi2 := mul_le_mul_of_nonneg_right hi (show 0 ≤ (x : ℚ)^2 by positivity)
  have mid := mul_le_mul_of_nonneg_left comp (show 0 ≤ (x : ℚ)^3 by positivity)
  have py : (0:ℚ) < (x : ℚ) + 85 := by positivity
  unfold majorant
  push_cast
  field_simp
  linarith only [prod,hi2,mid,show 0 ≤ (x : ℚ)^6 by positivity]

theorem isolate_level {C x n : ℕ} (pos : 6000 ≤ x)
    (width : x ≤ 36*n) (fast : x*x*x ≤ 6*C)
    (slow : 1200000*C ≤ x*x*x*x) :
    ∃ y b : ℕ, x ≤ y ∧ y ≤ x+n ∧
      2*(b : ℚ)+1/4 ≤ majorant C (y+84) ∧ majorant C y ≤ 2*(b : ℚ)+1/3 := by
  have gap := fast_drop (by omega : 0 < x) width fast
  let b := ⌊majorant C (x+n) / 2⌋₊ + 1
  have posM : 0 ≤ majorant C (x+n) / 2 := by unfold majorant; positivity
  have endLt : majorant C (x+n) < 2*(b : ℚ) := by
    have h := Nat.lt_floor_add_one (majorant C (x+n)/2)
    unfold b
    push_cast
    linarith only [h]
  have front : 2*(b : ℚ)+1/3 < majorant C x := by
    have h := Nat.floor_le posM
    unfold b
    push_cast
    linarith only [gap,h]
  have reaches : ∃ y : ℕ, x ≤ y ∧ majorant C y ≤ 2*(b : ℚ)+1/3 :=
    ⟨x+n,by omega,by linarith only [endLt]⟩
  let y := Nat.find reaches
  have props : x ≤ y ∧ majorant C y ≤ 2*(b : ℚ)+1/3 := Nat.find_spec reaches
  have gt : x < y := by
    rcases props.1.eq_or_lt with h|h
    · exact (not_lt_of_ge props.2 (h ▸ front)).elim
    · exact h
  have last : y ≤ x+n := Nat.find_min' reaches ⟨by omega,by linarith only [endLt]⟩
  have cutoff : 2*(b : ℚ)+1/3 < majorant C (y-1) := by
    by_contra! fail
    exact Nat.find_min reaches (show y-1 < y by omega) ⟨by omega,fail⟩
  have l : x ≤ y-1 := by omega
  have hl := Nat.mul_le_mul l l
  have bnd : 1200000*C ≤ (y-1)*(y-1)*(y-1)*(y-1) :=
    le_trans slow (Nat.mul_le_mul (Nat.mul_le_mul hl l) l)
  have lower := slow_drop (by omega) bnd
  rw [show y-1+85=y+84 by omega] at lower
  exact ⟨y,b,gt.le,last,by linarith only [cutoff,lower],props.2⟩

#print axioms isolate_level
end BCert.Chain
