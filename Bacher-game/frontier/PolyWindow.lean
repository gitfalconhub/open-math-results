import Reciprocal
import Stride

/-!
A reciprocal-parity lemma for windows of fixed relative width. Increasing
the permitted exponent costs a larger fixed constant and a higher
difference order. It requires no primality or divisibility assumptions.
-/
namespace BCert.Chain.Poly

variable {W D T r C x h n N : ℕ}

private theorem jet_limits (px : 0 < x) (pt : 0 < T)
    (fit : (N+(r+2))*h ≤ 2*x) (up : T*(C*factor r h) ≤ x^(r+2)) {i : ℕ} (hi : i < N) :
    ((C*factor r h : ℕ) : ℚ) / ↑((3*x)^(r+2)) ≤
        jets (sampled C x h) r i - jets (sampled C x h) r (i+1) ∧
    jets (sampled C x h) r i - jets (sampled C x h) r (i+1) ≤ 1/(T : ℚ) := by
  have high : x+i*h+(r+2)*h ≤ 3*x := by
    have hi' := Nat.mul_le_mul_right h hi.le
    rw [Nat.add_mul] at fit
    omega
  have low : x ≤ x+i*h := by omega
  obtain ⟨left,right⟩ := bounds low high
  have speed : T*(C*factor r h) ≤ rack (x+i*h) h (r+2) := le_trans up left
  have den : (0:ℚ) < ↑(rack (x+i*h) h (r+2)) := by
    exact_mod_cast positive (by omega : 0 < x+i*h) h (r+2)
  have eq : jets (sampled C x h) r i - jets (sampled C x h) r (i+1) =
      jets (sampled C x h) (r+1) i := by rw [jets]
  rw [eq,differences px (r+1) i,Nat.mul_assoc C]
  constructor
  · apply div_le_div_of_nonneg_left (by positivity) den
    exact_mod_cast right
  · have tq : (0:ℚ) < T := by exact_mod_cast pt
    apply (div_le_div_iff₀ den tq).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast speed

private theorem good_slide (px : 0 < x) (pt : 0 < T)
    (fit : (N+(r+2))*h ≤ 2*x) (up : T*(C*factor r h) ≤ x^(r+2))
    (down : T*(3*x)^(r+2) ≤ N*(C*factor r h)) :
    Slide T (jets (sampled C x h) r) 0 N := by
  refine ⟨Nat.zero_le _,?_,?_⟩
  · have tot := (walk (G:=jets (sampled C x h) r) (Nat.zero_le N)
      (fun i _ hi => jet_limits (i:=i) px pt fit up hi)).1
    apply le_trans _ tot
    rw [Nat.cast_zero,sub_zero,← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast down
  · intro i _ hi
    obtain ⟨l,rhs⟩ := jet_limits px pt fit up hi
    exact ⟨le_trans (by positivity) l,rhs⟩

theorem one_level (pw : 0 < W) (pd : 0 < D) (pr : 1 ≤ r)
    (px : 0 < x) (width : x ≤ W*n)
    (low : x^(r+1) < D*C)
    (high : newBound W D (size r) r*C ≤ x^(r+2)) :
    ∃ q : ℕ, x ≤ q ∧ q ≤ x+n ∧ (C/q)%2=0 := by
  have pt : 0 < size r := lt_of_lt_of_le (by decide) (size_ge r)
  let h := stepSize W D (size r) r
  let N := x/(W*h)
  obtain ⟨short,fit,up,down⟩ := quantitative pw pd pt pr low high
  obtain ⟨i,_,last,z,hit,cap⟩ := reach (good_slide px pt fit up down)
  have total : N*h ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ pw
    rw [Nat.mul_comm n]
    exact le_trans short width
  have inside : i*h ≤ n := le_trans (Nat.mul_le_mul_right h last) total
  exact ⟨x+i*h,by omega,by omega,even_of_reach (by omega) hit cap⟩

theorem polynomial_window (pw : 0 < W) (e : ℕ) :
    ∃ D : ℕ, 0 < D ∧ ∀ {C x n : ℕ}, 0 < x → x ≤ W*n →
      x^3 ≤ 6*C → D*C ≤ x^(e+3) →
      ∃ q : ℕ, x ≤ q ∧ q ≤ x+n ∧ (C/q)%2=0 := by
  induction e with
  | zero =>
    refine ⟨7,by decide,?_⟩
    intro C x n px _ fast slow
    have pos : 0 < x^3 := pow_pos px _
    change 7*C ≤ x^3 at slow
    omega
  | succ e ih =>
    obtain ⟨D,pd,prior⟩ := ih
    let r := e+2
    refine ⟨newBound W D (size r) r,by unfold newBound;exact Nat.succ_pos _,?_⟩
    intro C x n px width fast slow
    by_cases easy : D*C ≤ x^(e+3)
    · exact prior px width fast easy
    rw [show e.succ+3=r+2 by unfold r;omega] at slow
    exact one_level (r:=r) pw pd (by unfold r;omega) px width (lt_of_not_ge easy) slow

#print axioms polynomial_window
end BCert.Chain.Poly
