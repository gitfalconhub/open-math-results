import RunTariff
import FourWitness

namespace BCert.Advance.Fast
open BCert.Window BCert.Window.Runs
noncomputable section
variable {v f A H : Word} {a n r t j : Nat}

/-- Count qualifying sites in (a,a+n]. -/
def hits (H : Word) (a n : Nat) := total (fun r => bit (H (r+1))) a n

theorem hitStep (lo : a≤j) (lt : j<t) (mark : H t) :
    hits H a (j-a)+1 ≤ hits H a (t-a) := by
  have g := BCert.Window.mono (c:=fun r => bit (H (r+1))) (a:=a)
    (by omega : j-a ≤ t-a-1)
  unfold hits
  rw [show t-a=t-a-1+1 by omega,total,show a+(t-a-1)+1=t by omega,
    show bit (H t)=1 by simp [bit,mark]]
  omega

theorem hitCost (pay : markedBetween v f a n) (marks : ∀ j, f j → H j) :
    runCount v a n ≤ 1 + hits H a n := by
  have start : ∀ j, a+2≤j → f j → 2≤4*hits H a (j-a) := by
    intro j x y
    have := hitStep (Nat.le_refl a) (by omega) (marks j y)
    omega
  have jump : growsAt v f (fun j => 4*hits H a (j-a)) a := by
    intro j t r lo _ right u w _
    have := hitStep (by omega : a≤j) (by omega) (marks t right)
    dsimp;omega
  have bound : ∀ j, a+2≤j → j<a+n → f j → 4*hits H a (j-a)≤4*hits H a n := by
    intro j _ hi _
    exact Nat.mul_le_mul_left 4 (BCert.Window.mono (by omega))
  have := tariff pay start jump _ bound
  omega

def upto (A : Word) (a j : Nat) := changes A a (j-a)

theorem uptoMono (A : Word) (a : Nat) (le : j≤t) : upto A a j ≤ upto A a t :=
  BCert.Window.mono (by omega)

theorem stepAcross (lo : a≤j) (lt : j<t) (diff : ¬(A j ↔ A t)) :
    upto A a j+1 ≤ upto A a t := by
  have x := uptoMono A a (Nat.le_of_lt lt)
  apply Classical.byContradiction
  intro no
  have eq := constant (by omega : j-a ≤ t-a) (by
    change upto A a t = upto A a j;omega : changes A a (t-a)=changes A a (j-a))
  rw [show a+(j-a)=j by omega,show a+(t-a)=t by omega] at eq
  exact diff eq

theorem twoSteps (lo : a≤j) (off : ¬A j) (endOff : ¬A t)
    (mid : ∃ r, j<r ∧ r<t ∧ A r) : upto A a j+2 ≤ upto A a t := by
  obtain ⟨r,x,y,z⟩ := mid
  have l := stepAcross lo x (A:=A) (fun h => off (h.mpr z))
  have u := stepAcross (by omega : a≤r) y (A:=A) (fun h => endOff (h.mp z))
  omega

theorem spikeCost (pay : markedBetween v f a n) (marks : ∀ j, f j → spike A j)
    (buffer : ∀ j t r, f j → f t → j<r → r+2≤t → v r → ∃ u, j<u ∧ u<t-2 ∧ A u) :
    4*runCount v a n ≤ changes A a n+6 := by
  have two : ∀ t, a+2≤t → f t → upto A a (t-2)+2≤upto A a t := by
    intro t hi mark
    have h := marks t mark
    exact twoSteps (by omega) h.1 h.2.2 ⟨t-1,by omega,by omega,h.2.1⟩
  have start : ∀ t, a+2≤t → f t → 2≤upto A a t := by
    intro t x y;have := two t x y;omega
  have jump : growsAt v f (upto A a) a := by
    intro j t r lo left right u w on
    have m := twoSteps (by omega : a≤j) (marks j left).2.2
      (marks t right).1 (buffer j t r left right u w on)
    have := two t (by omega) right
    omega
  exact tariff pay start jump _ (fun j _ hi _ => BCert.Window.mono (by omega))

#print axioms hitCost
#print axioms stepAcross
#print axioms spikeCost
end
end BCert.Advance.Fast
