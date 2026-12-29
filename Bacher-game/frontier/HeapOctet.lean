import HeapDiagonal
import Windows

namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}

open BCert.Window

def sameHeap (L : Set Pos) (x : ℕ) : Prop := P L x x

theorem octet (law : IsPSet L) (hx : 8 ≤ x) (m : x%8=0) :
    ¬sameHeap L x ∧ sameHeap L (x+1) ∧ ¬sameHeap L (x+2) ∧ ¬sameHeap L (x+3) ∧
    ¬sameHeap L (x+4) ∧ ¬sameHeap L (x+5) ∧ sameHeap L (x+6) ∧
    (sameHeap L (x+7) ↔ ¬P L (x+1) (x+5)) ∧ ¬sameHeap L (x+8) := by
  have hi : 4 ≤ x/2 := by omega
  obtain ⟨_,d,_,h,_,_,_,v,b,_⟩ := table law hi (by omega)
  have f : ¬D L (x/2+1) (x/2+1) :=
    fun a => ((cornerD law (by omega : 2 ≤ x/2+1)).mp a).2 h
  have g : D L (x/2+3) (x/2+3) ↔ ¬D L (x/2) (x/2+2) := by
    have e := (diagonal law (by omega : 2 ≤ x/2+3)).mpr (by omega)
    have nh : ¬H L (x/2+3) (x/2+3) := fun t =>
      ((onH law (by omega : 2 ≤ x/2+3)).mp t).2.2 e
    rw [cornerD law (by omega),and_iff_left nh,show x/2+3-1=x/2+2 by omega,b]
  unfold D at d f v g
  rw [show 2*(x/2)=x by omega] at d g
  rw [show 2*(x/2+1)+1=x+3 by omega] at f
  rw [show 2*(x/2+2)+1=x+5 by omega] at v g
  rw [show 2*(x/2+3)+1=x+7 by omega] at g
  have k (y : ℕ) (p : 8 ≤ y) (ev : y%2=0) : sameHeap L y ↔ y%8=6 :=
    equal_even law (by omega) ev
  exact ⟨fun t => (show x%8≠6 by omega) ((k x hx (by omega)).mp t),d,
    fun t => (show (x+2)%8≠6 by omega) ((k _ (by omega) (by omega)).mp t),f,
    fun t => (show (x+4)%8≠6 by omega) ((k _ (by omega) (by omega)).mp t),v,
    (k _ (by omega) (by omega)).mpr (by omega),g,
    fun t => (show (x+8)%8≠6 by omega) ((k _ (by omega) (by omega)).mp t)⟩

theorem differences (law : IsPSet L) (hx : 8 ≤ x) (m : x%8=0) :
    let t := Window.delta (sameHeap L)
    t x = 1 ∧ t (x+1) = 1 ∧ t (x+2) = 0 ∧ t (x+3) = 0 ∧
    t (x+4) = 0 ∧ t (x+5) = 1 ∧ t (x+6) + t (x+7) = 1 := by
  obtain ⟨a,b,c,d,e,f,g,_,h⟩ := octet law hx m
  dsimp only
  by_cases u : sameHeap L (x+7) <;> simp [Window.delta,a,b,c,d,e,f,g,h,u]

#print axioms octet
#print axioms differences

end BCert.Row12.Triangle
