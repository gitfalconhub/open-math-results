import RouteInterval
import RiseTerminal

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

/-! The two orientations of a change at edge j land at final
destinations R+2j+1 and R+2j. Selecting 2n destinations therefore
selects exactly the first n edges. -/

variable {p : Field} {r a : Nat}

theorem trim {f : Nat → Nat} {x u v : Nat} {w : Word} (le : u≤v)
    (h : ∀ j, w (x+j) ↔ j<u) :
    total (fun t => bit (w t) * f t) x v = total f x u := by
  have base : ∀ i, i≤u → total (fun t => bit (w t) * f t) x i = total f x i := by
    intro i
    induction i with
    | zero => simp [total]
    | succ i ih =>
      intro g
      rw [total,total,ih (by omega)]
      simp [bit,(h i).mpr (by omega)]
  induction v with
  | zero =>
    obtain rfl : u=0 := by omega
    simp [total]
  | succ v ih =>
    by_cases z : u≤v
    · rw [total,ih z]
      simp [bit,h v,show ¬v<u by omega]
    obtain rfl : u=v+1 := by omega
    exact base _ (by omega)

theorem sums (h : phase p r a) (hr : 3≤r) (ev : r%2=0)
    (ha : a%2=0) (n : Nat) :
    changes (GapCut.sample (p.E r) a) 0 n =
    total (fun t => bit (short p r t)) (a+1) (2*n) +
    total (fun t => bit (long p r t)) (a+3) (2*n) := by
  unfold changes
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have u : ¬front p r (a+3+(2*n+1)) :=
      fun m => (by omega : ¬(a+3+(2*n+1))%2=1) ((front_at h hr ev (by omega)).mp m)
    have v : front p r (a+1+2*n) := (front_at h hr ev (by omega)).mpr (by omega)
    have s : bit (short p r (a+1+2*n))=0 := by simp [bit,short,v]
    have d : bit (long p r (a+3+(2*n+1)))=0 := by simp [bit,long,u]
    rw [total,Nat.zero_add,ih,pair h hr ev ha,show 2*(n+1)=2*n+1+1 by omega]
    simp only [total.eq_2,s,d,show a+1+(2*n+1)=a+2*n+2 by omega,
      show a+3+2*n=a+2*n+3 by omega]
    omega

#print axioms trim
#print axioms sums
end Track
end
end BCert.RiseTransfer
