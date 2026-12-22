import EvenRay
import RaySix

namespace BCert.RayGap
open Multiset PairWindow
variable {S : Set ℕ} {a b d x y r s : ℕ}

/-- One ray witness forbids a gap in the entire tail, even if the witness
    itself is the only member in its residue. -/
theorem separated (good : Good S) (ha : a∈S) (hb : b∈S) (pa : 2≤a)
    (even : a%2=0) (pb : 0<b) (ray : b%a=1 ∨ b%a=a-1)
    (hx : x∈S) (hy : y∈S) (bx : bound a b≤x) (by' : bound a b≤y) :
    (x+b)%(2*a)≠y%(2*a) := by
  obtain ⟨L,law⟩ := BCert.exists_game
  have ab : a≠b := by
    intro e
    subst b
    rw [Nat.mod_self] at ray
    omega
  exact by_period law good (by omega) pb ha hb ab
    (fun _ hn => EvenRay.period_sharp law pa even pb ray hn) hx hy bx by'

/-- Scaled form of the forbidden gap, stated for normalized members. -/
theorem scaled (good : Good S) (hd : 0<d) (ha : d*a∈S) (hb : d*b∈S) (pa : 2≤a)
    (even : a%2=0) (pb : 0<b) (ray : b%a=1 ∨ b%a=a-1) :
    Avoids {n | d*n∈S} (2*a) b :=
  ⟨bound a b,fun _ bx hx _ by' hy =>
    separated (S := {n | d*n∈S}) (pull good hd) ha hb pa even pb ray hx hy bx by'⟩

theorem excludes (good : Good S) (hd : 0<d) (ha : d*a∈S) (hb : d*b∈S) (pa : 2≤a)
    (even : a%2=0) (pb : 0<b) (ray : b%a=1 ∨ b%a=a-1)
    (hr : Recurs {n | d*n∈S} (2*a) r) (eq : (r+b)%(2*a)=s%(2*a)) :
    ¬ Recurs {n | d*n∈S} (2*a) s :=
  (scaled good hd ha hb pa even pb ray).excludes hr eq

/-- If 6d belongs to S, all sufficiently large normalized multiples of d
    belong to one of four fixed lists of at most three classes modulo 12. -/
theorem six (good : Good S) (hd : 0<d) (h6 : d*6 ∈ S) :
    Three {n | d*n∈S} := by
  apply of_avoidance (pull good hd) h6
  intro b hb eb
  exact scaled (a:=6) (b:=b) good hd h6 hb (by decide) (by decide) (by omega) (by omega)

#print axioms separated
#print axioms scaled
#print axioms excludes
#print axioms six
end BCert.RayGap
