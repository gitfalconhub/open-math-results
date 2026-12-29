import FourSpacing
import RunPrices
import RunOverlay

namespace BCert.Advance.Fast
open Field BCert.Window
variable {L : Field} {i p s j r t a n : Nat}
open BCert.Window.Runs

theorem Four.pays (Q : Four L i p) (R : Laws L)
    (lo : 2≤a) (hi : 2*(a+n)<i) :
    markedBetween (setAt L i (p+2)) (freshFlat L i p) a n := by
  intro u t x y z f g h
  exact Q.charge R (by omega) y (by omega) f g h

theorem Four.bounds (Q : Four L i p) (R : Laws L)
    (lo : 2≤a) (hi : 2*(a+n)<i) :
    4*runCount (setAt L i (p+2)) a n ≤ n+5 ∧
    runCount (setAt L i (p+2)) a n ≤ 1+
      hits (matchAt (beam L i (p+2)) (control L (i-3) p) (witnessRow L (i-3) p)) a n ∧
    4*runCount (setAt L i (p+2)) a n ≤ changes (control L (i-3) p) a n+6 := by
  have pay := Q.pays R lo hi
  exact ⟨fourRate pay (fun _ _ _ => Q.spacing R),hitCost pay (fun _ => Q.matchSite R),
    spikeCost pay (fun _ h => (Q.matchSite R h).2.2.1) (fun _ _ _ => Q.buffer R)⟩

/-- Number of runs allowed for the new mixed term, combining
three independent estimates on the interior. -/
noncomputable def limit4 (G A T : Word) (q : Nat) :=
  1 + min ((q+1)/4) (min (1+hits (matchAt G A T) 3 (q-4)) ((changes A 3 (q-4)+6)/4))

theorem Four.price (Q : Four L i p) (R : Laws L) {m : Nat}
    (bound : 2*(1+m)<i) (incl : p/2≤m+2) :
    runCount (setAt L i (p+2)) 1 m ≤
      limit4 (beam L i (p+2)) (control L (i-3) p) (witnessRow L (i-3) p) (p/2) := by
  have ⟨u,ep,_,_,_⟩ := Q.size
  have w := Q.idx
  have split := splitRun (setAt L i (p+2)) (by omega : 2≤m)
  have endEq : runCount (setAt L i (p+2)) 3 (m-2) =
      runCount (setAt L i (p+2)) 3 (p/2-4) := by
    apply endRun (by omega)
    intro j h k on
    have := (Q.toTop.lit R (by omega) (by omega) on).1
    omega
  rw [endEq] at split
  obtain ⟨c,d,e⟩ := Q.bounds R (by omega : 2≤3) (by omega : 2*(3+(p/2-4))<i)
  unfold limit4
  omega

theorem Four.window (Q : Four L i p) (R : Laws L)
    (lo : 1≤a) (le : 2*(a+n)<i) :
    changes (endRead L i (p+2)) a n ≤ changes (endRead L i p) a n +
      2*limit4 (beam L i (p+2)) (control L (i-3) p) (witnessRow L (i-3) p) (p/2) := by
  have w := Q.idx
  have big := Q.large
  have even := Q.even
  have cap : 2*(1+(i/2-2))<i := by omega
  have h := Q.toTop.overlay R cap lo (by omega : a+n≤1+(i/2-2))
  have cost := Q.price R cap (by omega)
  rw [Nat.add_sub_cancel] at h
  omega

#print axioms Four.pays
#print axioms Four.bounds
#print axioms Four.price
#print axioms Four.window
end BCert.Advance.Fast
