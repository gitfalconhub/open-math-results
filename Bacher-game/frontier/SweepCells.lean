import SweepPlain

namespace BCert.Sweep
open Window Finset
open scoped Classical
noncomputable section

def bit (v : Word) (r : ℕ) : Bool := decide (v r)
def price (v : Word) (a i : ℕ) :=
  delta v (a+2*i)+delta v (a+2*i+1)

theorem price_sum (v : Word) (a n : ℕ) :
    ∑ i ∈ range n, price v a i = changes v a (2*n) := by
  unfold changes
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,total,total]
    unfold price
    simp only [Nat.add_assoc]

theorem weight_ok (v : Word) (a i : ℕ) (z : Bool)
    (off : z = true → ¬ v (a+2*i+1)) :
    weight z (bit v (a+2*i)) (bit v (a+2*(i+1))) ≤ price v a i := by
  unfold price bit delta
  rw [show a+2*(i+1)=a+2*i+1+1 by omega]
  by_cases l : v (a+2*i) <;> by_cases r : v (a+2*i+1+1) <;>
    by_cases m : v (a+2*i+1) <;> cases z <;> simp_all [weight]

variable {a n m : ℕ}

def tests (f : Word) (a i : ℕ) : Duo :=
  (bit f (a+2*i+1),bit f (a+2*(i+1)))

def visible (g v : Word) (a i : ℕ) : Duo :=
  (bit g (a+2*i),bit v (a+2*i))

def compatible (a n : ℕ) (f g v : Word) : Prop :=
  ∀ i, i<n →
    (f (a+2*i+1) → ¬v (a+2*i+1)) ∧
    Solo.valid (tests f a i) (visible g v a i) (visible g v a (i+1))

def ZeroTag (_ : ℕ) := ()

theorem plain_rate (f g v : Word) (ok : compatible a n f g v)
    (freq : Frequent (depth 11 2 10 m) (depth 11 2 10 m) n ZeroTag (tests f a)) :
    2*m*n ≤ (11*m+1)*changes v a (2*n) := by
  rw [← price_sum]
  let cash (s : Solo.State) (i : ℕ) := Solo.credit s (visible g v a i)
  apply rate Solo.balance (by decide) (by decide) (fun _ => 0) _ _ _ freq
  apply budget _ _ _ _ cash (fun _ _ => True) (fun i _ => ⟨trivial,Solo.free _⟩)
  intro i hi s _
  refine ⟨trivial,(Solo.certified _ _ _ _ (ok i hi).2).trans (Nat.add_le_add_left ?_ _)⟩
  apply weight_ok
  simpa only [tests,bit,decide_eq_true_eq] using (ok i hi).1

#print axioms price_sum
#print axioms weight_ok
#print axioms plain_rate
end
end BCert.Sweep
