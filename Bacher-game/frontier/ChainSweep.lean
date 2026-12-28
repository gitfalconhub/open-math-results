import ChainBand

/-!
A sufficient condition against the largest-minus-one opening, with an
arbitrary number of intervals. Each new starting point is allowed to be
exactly x above the previous one. No arithmetic choice is built in.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x k d : ℕ}

/-- The offset sequence is nondecreasing after subtracting (j-1)x. -/
theorem sweepMany (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (hk : 2≤k) (kd : k≤d) (ed : d%2=0)
    (slot : ℕ → ℕ)
    (hit : ∀ j, 2≤j → j≤k →
      slot j%2=0 ∧ (j-1)*x<slot j ∧ slot j<j*x ∧ ¬Q L x (slot j) ((d+j)*x-1))
    (step : ∀ j, 2≤j → j<k → slot j+x ≤ slot (j+1)) :
    ¬Q L x (k*x) ((d+k)*x-1) := by
  have go (j : ℕ) (lj : 2≤j) (jk : j≤k) :
      ∀ p, p%2=0 → slot j<p → p≤j*x → Q L x (p-1) ((d+j)*x-1) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain ⟨es,ls,_,base⟩ := hit j lj jk
      have eb := evenMul ex (d+j)
      have xt : x≤(j-1)*x := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right x (show 1≤j-1 by omega)
      have tall : 2*(j*x) ≤ (d+j)*x := by
        rw [←Nat.mul_assoc]
        exact Nat.mul_le_mul_right x (by omega)
      intro p ep sp pj
      refine sweep (y:=j*x) law px ex (by omega) (by omega) es (by omega) base
        ?_ ep sp pj
      intro b be sb bj
      by_cases first : j=2
      · subst j
        exact firstInterval law px ex (by omega) (by omega) be (by omega) bj
      have bound := step (j-1) (by omega) (by omega)
      rw [show j-1+1=j by omega] at bound
      have left : (j-1)*x+x=j*x := by
        rw [←Nat.succ_mul,show (j-1).succ=j by omega]
      have right : (d+(j-1))*x+x=(d+j)*x := by
        rw [←Nat.succ_mul,show (d+(j-1)).succ=d+j by omega]
      rw [show b-1-x=b-x-1 by omega,show (d+j)*x-1-x=(d+(j-1))*x-1 by omega]
      exact ih (j-1) (by omega) (by omega) (by omega) (b-x) (by omega)
        (by omega) (by omega)
  have big := Nat.mul_le_mul_right x hk
  exact down₂ law (by omega) (go k hk le_rfl _ (evenMul ex k)
    (hit k hk le_rfl).2.2.1 le_rfl)

/-- If a denominator in a specified window gives an even quotient, the
    first move reducing x by one witnesses the starting point. -/
theorem windowStart {a q s : ℕ} (law : IsPSet L)
    (pa : 0<a) (aq : a<q) (ps : 0 < s)
    (even : (s*a-1)/q%2=0) : ¬Q L (2*a) (2*q) (s*(2*a)-1) := by
  let i := (s*a-1)/q
  have sa := Nat.mul_pos ps pa
  have pq : 0<q := by omega
  have lower : i*q ≤ s*a-1 := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have upper : s*a-1 < i*q+q := by
    rw [←Nat.succ_mul,Nat.mul_comm i.succ q]
    exact Nat.lt_mul_div_succ _ pq
  have xx : s*(2*a)=2*(s*a) := Nat.mul_left_comm _ _ _
  have yy : i*(2*q)=2*(i*q) := Nat.mul_left_comm _ _ _
  exact start law (by omega) (by omega) (by omega) (by omega) (by omega)
    (show i%2=0 from even) (by omega) (by omega)

#print axioms sweepMany
#print axioms windowStart
end BCert.Chain
