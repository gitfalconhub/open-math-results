import PulseBound

/-! An adjacent extension of a run adds no new run.
The first two sites are charged at most once. -/
namespace BCert.Advance.Fast
open BCert.Window BCert.Window.Runs
variable {f z v u w : Word} {a n l m : Nat} {L : Field} {i b : Nat}

theorem shortRun (v : Word) (a : Nat) : runCount v a 1 ≤ 1 := by
  by_cases x : v a <;> by_cases y : v (a+1) <;> simp [runCount,total,rising,bit,x,y]

theorem nextRun (v : Word) (a n : Nat) :
    runCount v a (n+1) = runCount v a n + rising v (a+n) := by
  unfold runCount;rw [total,Nat.add_assoc]

theorem splitRun (v : Word) (le : 2≤n) :
    runCount v 1 n ≤ 1 + runCount v 3 (n-2) := by
  have h := shortRun v 1
  have x : rising v (1+1) ≤ bit (v 3) := by
    by_cases p : v 3 <;> by_cases q : v 2 <;> simp [rising,bit,p,q]
  have e := nextRun v 1 1
  rw [show 1+1=2 by rfl] at e x
  unfold runCount at h e ⊢
  rw [splitCost le,show 1+2=3 by rfl]
  omega

theorem endRun (le : l≤n) (last : ∀ j, a+l<j → j≤a+n → ¬v j) :
    runCount v a n = runCount v a l := by
  induction n with
  | zero => rw [show l=0 by omega]
  | succ n ih =>
    by_cases eq : l=n+1
    · rw [eq]
    have h := ih (by omega) (fun j lo h => last j lo (by omega))
    have z : rising v (a+n)=0 := by
      have y := last (a+n+1) (by omega) (by omega)
      simp [rising,bit,y]
    rw [nextRun,z,Nat.add_zero,h]

theorem atMost (v : Word) (lo : 1≤a) (le : a+n≤1+m) :
    changes v a n ≤ changes v 1 m := by
  unfold changes
  rw [splitCost (by omega : a-1≤m),show 1+(a-1)=a by omega]
  have y : total (delta v) a n ≤ total (delta v) a (m-(a-1)) := BCert.Window.mono (by omega)
  omega

theorem extendRun (first : ¬z 1)
    (near : ∀ j, 1≤j → j<1+n → z (j+1) → v j) :
    runCount (fun j => v j ∨ z j) 1 n ≤ runCount v 1 n := by
  induction n with
  | zero => simp [runCount,total,first]
  | succ n ih =>
    have prev := ih fun j lo hi => near j lo (by omega)
    have ch : rising (fun j => v j ∨ z j) (1+n) ≤ rising v (1+n) := by
      have h := near (1+n) (by omega) (by omega)
      by_cases p : v (1+n) <;> by_cases q : v (1+n+1) <;>
        by_cases s : z (1+n) <;> by_cases r : z (1+n+1) <;> simp_all [rising,bit]
    rw [nextRun,nextRun];omega

theorem Top.overlay (Q : Top L i b) (R : Laws L)
    (bound : 2*(1+m)<i) (lo : 1≤a) (le : a+n≤1+m) :
    changes (endRead L i b) a n ≤ changes (endRead L i (b-2)) a n +
      2*runCount (setAt L i b) 1 m := by
  let v : Word := fun j => setAt L i b j ∨ nextAt L i b j
  have x := overlay_cost (u:=endRead L i b) (v:=v) (w:=endRead L i (b-2)) (a:=a) (n:=n)
    (fun r l h => Q.update R (by omega) (by omega))
  have y := atMost v lo le
  have z : runCount v 1 m ≤ runCount (setAt L i b) 1 m := by
    apply extendRun
    · intro on
      have := (Q.left R (by omega : 1≤1) (by omega) on).1;omega
    intro j hj hi on
    exact (Q.left R (by omega) (by omega) on).2.1
  have := count_eq v 1 m
  omega

#print axioms splitRun
#print axioms endRun
#print axioms extendRun
#print axioms Top.overlay
end BCert.Advance.Fast
