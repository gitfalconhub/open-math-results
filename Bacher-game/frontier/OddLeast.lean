import OddExact
import OddFamilySharp

/- For every odd a, every scale k and d=3a+1, the least eventual
   period for the actual hereditary test along the k-grid is 2ad.
   The onset in the normalized variable is independent of k. -/
namespace BCert.OddFamily
open OddRow (next_bridge next_aligned)
variable {a d k : ℕ}

theorem least (hk : 0 < k) (oa : a%2=1) (hd : d=3*a+1) (p : ℕ) :
    (∃ N, ∀ n≥N,
      Good (members [k*(n+p),k*d,k*a]) ↔ Good (members [k*n,k*d,k*a])) ↔ 2*a*d ∣ p := by
  obtain ⟨L,law⟩ := BCert.exists_game
  subst d
  obtain ⟨J,bound,cols⟩ := next_bridge law oa
  exact sharp law hk oa rfl bound cols (next_aligned law oa rfl J) p

open scoped Classical in
theorem uniform {L : Set Pos} (law : IsPSet L) (oa : a%2=1) (hd : d=3*a+1) :
    ∃ J≥d, ∀ k>0, Good (members [k*d,k*a]) ∧
      ∀ x>J,
        (Good (members [k*(x+2*a*d),k*d,k*a]) ↔ Good (members [k*x,k*d,k*a])) ∧
        (Good (members [k*x,k*d,k*a]) → x%2=0) ∧
        (successful k a d x).card = if Agree L a d x then (a+1)/2 else 0 := by
  subst d
  obtain ⟨J,bound,cols⟩ := next_bridge law oa
  refine ⟨J,bound,fun k hk => ⟨base law hk oa rfl,fun x hx => ?_⟩⟩
  refine ⟨period law hk oa rfl bound cols hx,?_,count law hk oa rfl bound cols hx⟩
  intro ok
  by_contra bad
  have t := ((pass_iff law hk oa rfl (by omega : 3*a+1<x)).mp ok).2.1
  exact cols.gone.2 x hx (by omega) t

#print axioms least
#print axioms uniform
end BCert.OddFamily
