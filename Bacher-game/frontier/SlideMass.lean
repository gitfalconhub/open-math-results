import PairMeans
import BadBases
import TwoHeights
import EveryWindow

/-!
Many successful starts produce many actual edges. At each fixed
digit sum all the starting edges move by the same translation.
-/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section
variable {p j d a n : ℕ}

theorem sum_pool (hp : 0<p) (s : Finset ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ r ∈ s, pool p d (f r) = pool p d (fun t => ∑ r ∈ s, f r t) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (fixed hp d (0:ℝ)).symm
  | @insert x s hx ih =>
    simp only [sum_insert hx, pool_add]
    rw [ih]

theorem shiftedMass (hp : 0<p) (s z : Finset ℕ) (v : ℕ → ℕ)
    (good : ℕ → ℕ → Prop)
    (lower : ∀ r ∈ s, (3:ℝ)/65 ≤ pool p d (fun t => if good r t then (1:ℝ) else 0))
    (hit : ∀ t, t≤d*p → ∀ r ∈ s, good r t → r+v t ∈ z) :
    3*s.card ≤ 65*z.card := by
  let f := fun r t => if good r t then (1:ℝ) else 0
  have small (t : ℕ) (ht : t ≤ d*p) : ∑ r ∈ s, f r t ≤ (z.card : ℝ) := by
    simp only [f,sum_boole]
    have q : (s.filter fun r => good r t).card ≤ z.card := by
      apply card_le_card_of_injOn (fun r => r+v t)
      · intro r h
        exact hit t ht r (mem_filter.mp h).1 (mem_filter.mp h).2
      · intro x _ y _ h
        exact Nat.add_right_cancel h
    exact_mod_cast q
  have main : (s.card : ℝ)*(3/65) ≤ (z.card : ℝ) := by
    calc
      _ = ∑ _r ∈ s, (3:ℝ)/65 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ r ∈ s, pool p d (f r) := sum_le_sum lower
      _ = _ := sum_pool hp s f
      _ ≤ pool p d (fun _ => (z.card : ℝ)) := upper d small
      _ = _ := fixed hp _ _
  have v : 3*(s.card : ℝ) ≤ 65*z.card := by linarith
  exact_mod_cast v

def dual (p j d : ℕ) [NeZero p] (r t : ℕ) :=
  0 < (angleAt p j d r t).im ∧ 0 < (angleAt p j d (r+1) t).im

set_option maxHeartbeats 550000 in
theorem mass [NeZero p] (hp : p.Prime) (odd : p%2=1) (hj : 0 < j)
    (lo : 0 < d) (hi : d < p) (large : barrier d 2048 < p)
    {r : ℕ} (safe : SafePair p d r) :
    (3:ℝ)/65 ≤ pool p d (fun t => if dual p j d r t then (1:ℝ) else 0) := by
  have h := two_heights (d:=d) hp.pos (fun t => angleAt p j d r t) (fun t => angleAt p j d (r+1) t)
    (fun _ => unit _) (fun _ => unit _)
    (fun a b l u e f nz => pairMeans hp odd hj lo hi large safe.1 safe.2.1
      (safe.2.2 a b l u e f nz))
  rw [pool_re] at h
  apply le_trans h
  apply upper
  intro t _
  unfold dual
  split_ifs <;> simp

/-- A purely modular condition on a site of a row. -/
def EvenInverse (k r : ℕ) : Prop :=
  r.Coprime k ∧ ∃ b, b%2=0 ∧ 0<b ∧ b<k ∧ b*r ≡ 1 [MOD k]

theorem singleHit [NeZero p] (hp : p.Prime) (gt : 2 < p) (hj : 0 < j)
    {r t : ℕ} (nd : ¬p ∣ r) (h : 0 < (angleAt p j d r t).im) :
    EvenInverse (p^(j*d+1)) (r+2*p^j*t) := by
  have dv : p ∣ 2*p^j*t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self p hj.ne') 2) t
  have u := mt (Nat.dvd_add_iff_left dv).mpr nd
  exact invert hp gt u (Nat.succ_pos _) (upper_half (a:=recip p j d r t) h)

theorem dualHit [NeZero p] (hp : p.Prime) (gt : 2 < p) (hj : 0 < j)
    {r t : ℕ} (safe : SafePair p d r) (h : dual p j d r t) :
    EvenInverse (p^(j*d+1)) (r+2*p^j*t) ∧ EvenInverse (p^(j*d+1)) (r+2*p^j*t+1) :=
  ⟨singleHit hp gt hj safe.1 h.1,by
    rw [Nat.add_right_comm]
    exact singleHit hp gt hj safe.2.1 h.2⟩

#print axioms shiftedMass
#print axioms mass
#print axioms dualHit
end
end BCert.Box
