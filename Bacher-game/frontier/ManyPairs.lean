import SlideMass
import SafeCount

/-!
A uniform lower bound for consecutive pairs of even canonical inverses
in each short interval. We sum over all available starting residues,
using a common translation for each digit sum.
-/
namespace BCert.Box
open Finset
open scoped Classical
variable {p d j n : ℕ}

theorem manyPairs (hp : p.Prime) (odd : p%2=1) (hj : 0 < j)
    (hd : 0 < d) (big : 8192*(d+1) < p) (large : barrier d 2048 < p)
    (wide : p^(j+2) ≤ n) (a : ℕ)
    (z : Finset ℕ)
    (includeHits : ∀ r, a≤r → r<a+n →
      EvenInverse (p^(j*d+1)) r → EvenInverse (p^(j*d+1)) (r+1) → r ∈ z) :
    n ≤ 22*z.card := by
  let _ : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨s,plenty,inside⟩ := safeCount hp big hj wide a
  have bound : 3*s.card ≤ 65*z.card := by
    apply shiftedMass hp.pos s z (fun t => 2*p^j*t) (dual p j d)
    · intro r hr
      exact mass hp odd hj hd (by omega) large (inside r hr).2.2
    · intro t ht r hr h
      obtain ⟨lo,hi,ok⟩ := inside r hr
      have up := Nat.mul_le_mul_left (2*p^j) ht
      have both := dualHit hp (by omega) hj ok h
      exact includeHits _ (by omega) (by omega) both.1 both.2
  omega

#print axioms manyPairs
end BCert.Box
