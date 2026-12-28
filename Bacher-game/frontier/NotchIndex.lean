import NotchTurn
import TailEvent

namespace BCert.Second.Trace
variable {i t r : Nat}

theorem indexed (hi : 6≤i) (hr : 5≤r) (fit : 2*r<i) (ht : 2≤t) (ev : t%2=0) :
    Inside i (atX i (t+1) r) := by
  have mul := Nat.mul_le_mul_left i ht
  have odd : (atX i (t+1) r-3)/i=t+1 := by
    unfold atX
    exact quotientBox (by omega) (by omega) (by omega)
  have q (j : Nat) (a : 1≤j) (b : j≤7) : (atX i (t+1) r+i-j)/i=t+2 := by
    unfold atX
    rw [Nat.mul_succ]
    apply quotientBox (by omega) <;> rw [Nat.mul_succ,Nat.mul_succ] <;> omega
  refine ⟨hi,?_,?_,?_,?_,?_,?_⟩
  · unfold atX
    rw [Nat.mul_succ]
    omega
  · rw [odd];omega
  · rw [q 3 (by omega) (by omega)];omega
  · rw [q 2 (by omega) (by omega)];omega
  · rw [show atX i (t+1) r-4+i-3=atX i (t+1) r+i-7 by unfold atX;omega,
      q 7 (by omega) (by omega)]
    omega
  rw [show atX i (t+1) r-4+i-2=atX i (t+1) r+i-6 by unfold atX;omega,
    q 6 (by omega) (by omega)]
  omega

theorem five_shape {p : Field} (hr : 1≤r) (hi : 6≤i) :
    Five p i (atX i (t+1) (r+4)) ↔
      band p i (t+2) r ∧ ¬band p i (t+2) (r+1) ∧ band p i (t+2) (r+2) ∧
      ¬band p i (t+2) (r+3) ∧ band p i (t+2) (r+4) := by
  have q (j : Nat) : atX i (t+2) j=atX i (t+1) j+i := jump i (t+1) j
  unfold band
  simp only [q]
  unfold atX
  let x := i*(t+1)+2*(r+4)
  have w : x-4+i-4=i*(t+1)+2*r+i := by unfold x;omega
  have y : x-4+i-2=i*(t+1)+2*(r+1)+i := by unfold x;omega
  have s : x+i-4=i*(t+1)+2*(r+2)+i := by unfold x;omega
  have v : x+i-2=i*(t+1)+2*(r+3)+i := by unfold x;omega
  rw [← w,← y,← s,← v]
  have u : x-4+i=x+i-4 := by unfold x;omega
  constructor
  · rintro ⟨⟨a,b,_⟩,⟨c,d,e⟩⟩
    exact ⟨a,b,c,d,e⟩
  rintro ⟨a,b,c,d,e⟩
  exact ⟨⟨a,b,by rw [u];exact c⟩,⟨c,d,e⟩⟩

#print axioms indexed
#print axioms five_shape
end BCert.Second.Trace
