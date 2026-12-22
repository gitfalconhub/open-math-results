import OddBoundNext
import ScaledTests

namespace BCert.OddRow.Bounded
open EvenRay (triple)
variable {L : Set Pos} {a d r k : ℕ}

theorem cols (law : IsPSet L) (oa : a%2=1) :
    Bridge L a (3*a+1) (limit a) :=
  OddFamily.bridge law oa rfl (limit_ge oa) (twice_plus_one law oa)

/-- Explicit threshold, independent of the other members of the set. -/
theorem obstruction (oa : a%2=1) (hk : 0<k) {S : Set ℕ} (good : Good S)
    (ha : k*a ∈ S) (hd : k*(3*a+1) ∈ S) {x : ℕ} (high : limit a < x)
    (hx : k*x ∈ S) : x%2=0 := by
  obtain ⟨L,law⟩ := exists_game
  have hit := Tests.subset_three good ha hd hx
  have gt := limit_ge oa
  have t := ((OddFamily.pass_iff law hk oa rfl (by omega : 3*a+1<x)).mp hit).2.1
  by_contra bad
  exact (cols law oa).gone.2 x high (by omega) t

open scoped Classical in
theorem count (law : IsPSet L) (oa : a%2=1) (hk : 0<k) (hd : d=3*a+1)
    {x : ℕ} (high : limit a < x) :
    (Good (members [k*(x+2*a*d),k*d,k*a]) ↔ Good (members [k*x,k*d,k*a])) ∧
    (OddFamily.successful k a d x).card =
      if OddFamily.Agree L a d x then (a+1)/2 else 0 := by
  obtain ⟨_,p,q⟩ := OddFamily.scaled law hk oa hd (by rw [hd];exact limit_ge oa)
    (twice_plus_one law oa)
  exact ⟨p _ high,q _ high⟩

/-- The next odd row still requires a sufficiently late hit. -/
theorem four_step (law : IsPSet L) (oa : a%2=1)
    (late : limit a < r+(5*a+1)) (odd : r%2=1) (hit : triple L a (4*a+1) r) :
    FromOdd L a (4*a+1) (cutoff a (4*a+1) r) := by
  have cp : a.Coprime (4*a+1) := by rw [Nat.coprime_mul_right_add_right];simp
  have mid : Bridge L a (4*a+1-a) (limit a) := by
    rw [show 4*a+1-a=3*a+1 by omega]
    exact cols law oa
  exact advance law oa (by omega) (by omega) cp mid (by omega) (by omega) odd hit

#print axioms obstruction
#print axioms count
#print axioms four_step
end BCert.OddRow.Bounded
