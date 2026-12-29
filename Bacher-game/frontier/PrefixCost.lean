import RunPieces
import NearSpace

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p r s j t a x y z w : Nat}
namespace Near
open BCert.Window.Runs
variable {n : Nat}

theorem gap3 (Q : Near L i p) (R : Laws L)
    (lo : 1≤j) (lt : j<s) (h : 5≤s) (hi : 2*s≤p)
    (one : setAt L i (p+2) j) (start : startAt L i p s) : j+3≤s := by
  have w := Q.idx
  have on := Q.toTop.lit R lo (by omega) one
  have z := Q.toBack.start R (by omega) (by omega) start.1 start.2
  by_cases e : j=s-1
  · rw [e] at on;exact (z.2.1 on).elim
  by_cases e : j=s-2
  · rw [e] at on;exact (z.1 on).elim
  omega

/-- All starts before s in the counted interval are shaded.
The final start s may be either shaded or clear. -/
theorem part (Q : Near L i p) (R : Laws L) (low : 5≤a) (le : a≤s) (hi : 2*s≤p)
    (start : startAt L i p s)
    (prior : ∀ r, a≤r → r<s → startAt L i p r → shade L i p r) :
    4*many (startAt L i p) a (s-a) ≤ s-a ∨
    (4*many (startAt L i p) a (s-a) ≤ s-a+1 ∧
      ∃ j, a≤j ∧ j+3≤s ∧ startAt L i p j ∧ startAt L i p (j+3)) := by
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases no : many (startAt L i p) a (s-a)=0
    · exact .inl (by omega)
    obtain ⟨t,l,u,b,eq⟩ := lastSeen (by omega : 0<many (startAt L i p) a (s-a))
    have dist := Q.gap3 R (by omega) (by omega) (by omega) hi b.1 start
    have old := ih t (by omega) l (by omega) b (fun r x y z => prior r x (by omega) z)
    by_cases big : t+4≤s
    · rcases old with z|⟨z,g⟩
      · exact .inl (by omega)
      obtain ⟨j,lm,sp,o1,o2⟩ := g
      exact .inr ⟨by omega,j,lm,by omega,o1,o2⟩
    have e : s=t+3 := by omega
    subst s
    rcases old with z|⟨_,j,lm,sp,o1,o2⟩
    · exact .inr ⟨by omega,t,l,by omega,b,start⟩
    exact False.elim (Q.single R (by omega) sp hi (prior t l (by omega) b) o1 o2 b start)

theorem cleanCost (Q : Near L i p) (R : Laws L)
    (lo : 5≤a) (hi : 2*(a+n)≤p) (off : ¬shade L i p a) :
    4*runCount (setAt L i (p+2)) a n ≤ n+5 := by
  have w := Q.idx
  apply fourRate (f:=spot L i p)
  · intro r t x y z
    exact Q.charge R (by omega) (Q.later R x (by omega) off) y (by omega)
  exact fun _ _ _ => Q.spacing R

theorem quarter (Q : Near L i p) (R : Laws L)
    (lo : 5≤a) (hi : 2*(a+n)≤p+2) :
    4*many (startAt L i p) a n ≤ n+5 := by
  by_cases active : ∃ r, a≤r ∧ r<a+n ∧ (startAt L i p r ∧ ¬shade L i p r)
  · obtain ⟨s,l,h,⟨start,off⟩,first⟩ :=
      firstSeen (v:=fun r => startAt L i p r ∧ ¬shade L i p r) active
    have prev := Q.part R lo l (by omega) start (fun r x y z =>
      Classical.byContradiction fun no => first _ x y ⟨z,no⟩)
    have cost := Q.cleanCost R (by omega) (by omega : 2*(s+(a+n-s-1))≤p) off
    have h2 : many (startAt L i p) s (a+n-s-1+1) ≤
        runCount (setAt L i (p+2)) s (a+n-s-1) := startsLe _ _ _
    rw [manySplit _ _ (by omega : s-a≤n),show a+(s-a)=s by omega,
        show n-(s-a)=a+n-s-1+1 by omega]
    rcases prev with z|⟨z,_⟩ <;> omega
  by_cases none : many (startAt L i p) a n=0
  · omega
  obtain ⟨s,l,h,y,e⟩ := lastSeen (by omega : 0<many (startAt L i p) a n)
  have prev := Q.part R lo l (by omega) y (fun r x e z =>
    Classical.byContradiction fun no => active ⟨r,x,by omega,z,no⟩)
  rcases prev with z|⟨z,_⟩ <;> omega

#print axioms gap3
#print axioms part
#print axioms cleanCost
#print axioms quarter
end Near
end BCert.Advance.Fast
