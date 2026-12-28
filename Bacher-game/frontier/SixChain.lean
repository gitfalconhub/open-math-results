import RowsFiveSix

/-! Classification of row five from column 11, and the ratio-six family. -/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x b c s d k : ℕ}

theorem fiveRow (law : IsPSet L) (cap : Ready x b)
    (hi : s≤b) (lo : 11 ≤ s) (odd : s%2=1) :
    Q L x (5*x) (s*x) := by
  have big := cap.large
  have hx := cap.even
  have px : 0<x := by omega
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have tall := Nat.mul_le_mul_right x lo
    have earlier (j : ℕ) (lj : 6≤j) (js : j < s) (ej : j%2=0) :
        ¬Q L x (5*x) (j*x) := by
      by_cases low : j≤10
      · by_cases six : j=6
        · subst j
          apply subtract₃ (t:=5*x) law (by simp) (by omega) (by omega)
          rw [show 6*x-5*x=x by omega,swap₂₃]
          exact oddMultiple (m:=5) law px hx (by decide) (by decide)
        apply dropMiddle law px (by omega)
        rw [show 5*x-x=4*x by omega]
        exact (fourOutcome (s:=j) law hx (by omega) (cap.four.lower (by omega))).mpr (by omega)
      have hj := Nat.mul_le_mul_right x (by omega : 12≤j)
      apply subtract₃ (t:=x) law (by simp) (by omega) px
      rw [show j*x-x=(j-1)*x by rw [Nat.sub_mul,one_mul]]
      exact ih (j-1) (by omega) (by omega) (by omega) (by omega)
    refine evenStep law px hx (by omega) (by omega) (by omega) (evenMul hx s)
      (cap.fiveUnit law hi lo odd) ?_ ?_ ?_
    · rw [show 5*x-x=4*x by omega]
      rw [fourOutcome law hx (by omega) (cap.four.lower hi)]
      omega
    · rw [show s*x-x=(s-1)*x by rw [Nat.sub_mul,one_mul]]
      exact earlier _ (by omega) (by omega) (by omega)
    · rw [← Nat.sub_mul]
      exact earlier _ (by omega) (by omega) (by omega)

theorem fiveOutcome (law : IsPSet L) (cap : Ready x b)
    (hi : s≤b) (lo : 11 ≤ s) : Q L x (5*x) (s*x) ↔ s%2=1 := by
  refine ⟨?_,fiveRow law cap hi lo⟩
  intro hit
  by_contra bad
  have big := cap.large
  have tall := Nat.mul_le_mul_right x lo
  refine subtract₃ (t:=x) law (by simp) (by omega) (by omega) ?_ hit
  rw [show s*x-x=(s-1)*x by rw [Nat.sub_mul,one_mul]]
  exact fiveRow law cap (by omega) (by omega) (by omega)

theorem sixRow (law : IsPSet L) (cap : Ready x b)
    (hi : 12*c≤b) (pc : 0<c) : Q L x (6*x) (12*c*x) := by
  have big := cap.large
  have hx := cap.even
  have px : 0<x := by omega
  induction c using Nat.strong_induction_on with
  | h c ih =>
    have tall := Nat.mul_le_mul_right x (by omega : 12 ≤ 12*c)
    have eq : 12*c*x-x=(12*c-1)*x := by rw [Nat.sub_mul,one_mul]
    have earlier := fiveRow (s:=12*c-1) law cap (by omega) (by omega) (by omega)
    refine evenStep law px hx (by omega) (by omega) (by omega) (evenMul hx _)
      (cap.reject law hi (by omega)) ?_ ?_ ?_
    · rw [show 6*x-x=5*x by omega]
      apply subtract₃ (t:=x) law (by simp) (by omega) px
      rw [eq]
      exact earlier
    · apply dropMiddle law px (by omega)
      rw [eq,show 6*x-x=5*x by omega]
      exact earlier
    · by_cases one : c=1
      · subst c
        rw [show 12*1*x-6*x=6*x by omega]
        exact eraseUpper law (by omega) (evenRatio (m:=6) law px hx (by decide) (by decide))
      have total : 12*(c-1)*x+12*x=12*c*x := by
        rw [← Nat.add_mul,show 12*(c-1)+12=12*c by omega]
      have upper := Nat.mul_le_mul_right x (by omega : 24 ≤ 12*c)
      apply subtract₃ (t:=6*x) law (by simp) (by omega) (by omega)
      rw [show 12*c*x-6*x-6*x=12*(c-1)*x by omega]
      exact ih (c-1) (by omega) (by omega) (by omega)

theorem sixGood (cap : Ready x b) (pd : 0<d) (pc : 0<c) (hi : 12*c≤b) :
    Good (members [12*c*d*x,6*d*x,d*x,d]) := by
  have big := cap.large
  rw [show 12*c*d*x=d*x*6*(2*c) by ring,show 6*d*x=d*x*6 by ring]
  apply proper_chain_scaled pd (by omega) (by decide) (by omega) cap.even (by decide) (by omega)
  intro L law
  rw [show x*6*(2*c)=12*c*x by ring,show x*6=6*x by omega]
  exact sixRow law cap hi pc

theorem sixLinear (pd : 0<d) (pc : 0<c) (hx : x%2=0)
    (large : 6708 ≤ x) (bound : 24*c≤x) :
    Good (members [12*c*d*x,6*d*x,d*x,d]) :=
  sixGood (Ready.linear hx large (by omega : 2*(12*c) ≤ x)) pd pc le_rfl

theorem sixPower (e : ℕ) :
    ∃ X : ℕ, ∀ {x c d : ℕ}, X ≤ x → x%2=0 → 0<c → c≤x^e → 0<d →
      Good (members [12*c*d*x,6*d*x,d*x,d]) := by
  obtain ⟨X,big,cap⟩ := powerReady (e+1)
  refine ⟨X,?_⟩
  intro x c d large ex pc upper pd
  have fits : 12*c ≤ x^(e+1) := by
    rw [pow_succ,Nat.mul_comm (x^e)]
    exact Nat.mul_le_mul (by omega) upper
  exact sixGood (cap x large ex) pd pc fits

theorem fiveLiftPower (e : ℕ) :
    ∃ X : ℕ, ∀ {x s : ℕ} {L : Set Pos}, IsPSet L → X ≤ x → x%2=0 →
      11 ≤ s → s ≤ x^e → (Q L x (5*x) (s*x) ↔ R L 5 s) := by
  obtain ⟨X,_,cap⟩ := powerReady e
  refine ⟨X,?_⟩
  intro x s L law large ex lo upper
  rw [fiveOutcome law (cap x large ex) upper lo, unit law (by decide) (by omega)]
  omega

#print axioms fiveRow
#print axioms fiveOutcome
#print axioms sixRow
#print axioms sixLinear
#print axioms sixPower
#print axioms fiveLiftPower
end BCert.Chain
