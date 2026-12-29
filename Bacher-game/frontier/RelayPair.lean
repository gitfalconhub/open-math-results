import RelayGame
namespace BCert.CrossLag
open Row12 Row12.Warm
variable {L : Set Pos} {k r : ℕ}

/-- Ordinary reading at the first odd quotient. -/
def init (L : Set Pos) (k r : ℕ) := E L (2*k) (2*k+2*r)

def far (k r : ℕ) := threshold (2*r+4)+4 ≤ 2*k

theorem spread (h : far k r) : 2*r + 9 ≤ 2*k := by
  unfold far threshold at h
  omega

theorem firstGroup (law : IsPSet L) (hr : 3 ≤ r) (h : far k r)
    (a : init L (k-2) (r+1)) (b : init L (k-1) r) (c : init L k (r-1)) :
    ¬E L (2*r) (2*k-2) ∧ ¬E L (2*(r-1)) (2*k) ∧
      (init L k r ↔ ¬E L (2*r) (2*k)) := by
  have big := spread h
  let y := 2*k+2*(r-1)
  have w := settledBox law (by omega : (2*r+4)%2=0) (by omega) (le_refl _)
  have e : E L (2*k-4) y := by
    unfold init at a
    rw [show 2*(k-2)+2*(r+1)=y by unfold y;omega,
        show 2*(k-2)=2*k-4 by omega] at a
    exact a
  have f : E L (2*k-2) y := by
    unfold init at b
    rw [show 2*(k-1)+2*r=y by unfold y;omega,
        show 2*(k-1)=2*k-2 by omega] at b
    exact b
  have off : ¬E L (2*k-4) (y+1) :=
    fun lit => ((Triangle.edgeE law (by omega) (by unfold y;omega)).mp lit).2.1 e
  have step := rise (i:=2*k) (j:=y) w h (by unfold y;omega)
    (by unfold y;omega) (by omega) (by unfold y;omega) off f c
  rw [show y-2*k+2=2*r by unfold y;omega,show y-2*k=2*(r-1) by unfold y;omega,
      show y+2=2*k+2*r by unfold y;omega] at step
  exact step

theorem secondGroup (law : IsPSet L) (hr : 3 ≤ r) (h : far k r)
    (a : init L k (r-1)) (b : init L (k+1) r) (g : H L (2*r) (2*k)) :
    ¬E L (2*(r-1)) (2*(k+1)) := by
  have big := spread h
  let x := 2*k+2*r
  have w := settledBox law (by omega : (2*r+4)%2=0) (by omega) (le_refl _)
  have e : E L (2*k) (x-2) := by
    rw [show x-2=2*k+2*(r-1) by unfold x;omega];exact a
  have f : E L (2*k+2) (x+2) := by
    rw [show x+2=2*(k+1)+2*r by unfold x;omega,
        show 2*k+2=2*(k+1) by omega];exact b
  have n : H L (x-2*k) (2*k) := by
    rw [show x-2*k=2*r by unfold x;omega];exact g
  unfold far at h
  have step := mixedBlock (i:=2*k) (x:=x) w (by omega) (by unfold x;omega)
    (by unfold x;omega) (by omega) (by unfold x;omega) e f n
  rw [show x-(2*k+2)=2*(r-1) by unfold x;omega,show 2*k+2=2*(k+1) by omega] at step
  exact step

#print axioms spread
#print axioms firstGroup
#print axioms secondGroup
end BCert.CrossLag
