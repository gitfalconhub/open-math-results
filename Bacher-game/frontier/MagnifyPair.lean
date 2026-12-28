import MagnifyMoves
import PairWindow

namespace BCert.Magnify
open PairWindow (pair)
open Multiset
variable {L : Set Pos} {a b e x : ℕ}

theorem unit (law : IsPSet L) (pa : 0<a) (pb : 0<b) :
    R L a b ↔ (a%2=1 ∧ b%2=1) ∨ (a%2=0 ∧ b%2=0 ∧ pair a b ∈ L) := by
  unfold R
  rw [cons_swap a 1,cons_swap b 1,cons_swap b a]
  exact BacherTriple.triple_outcome law pa pb

theorem evenR (law : IsPSet L) (pa : 0<a) (pb : 0<b) (ha : a%2=0) (hb : b%2=0) :
    R L a b ↔ pair a b ∈ L := by
  rw [unit law pa pb]
  simp [ha,hb]

theorem add (law : IsPSet L) (pa : 0<a) (pb : 0<b) :
    pair a (b+a) ∈ L ↔ pair a b ∉ L := by
  rw [PairWindow.swap,PairWindow.subtract law b a pb pa,PairWindow.swap]

theorem ratio (law : IsPSet L) (pa : 0<a) (pb : 0<b) (hb : b%2=0) :
    pair a (b*a) ∈ L := by
  rw [Nat.mul_comm]
  exact BacherTriple.even_ratio_pair law pa pb hb

theorem twice (law : IsPSet L) (pa : 0<a) (ha : a%2=0) : R L a (2*a) :=
  (evenR law pa (by omega) ha (by omega)).mpr (ratio law pa (by decide) (by decide))

theorem four (law : IsPSet L) (pa : 0<a) (ha : a%2=0) : R L a (4*a) :=
  (evenR law pa (by omega) ha (by omega)).mpr (ratio law pa (by decide) (by decide))

theorem thrice (law : IsPSet L) (pa : 0<a) (ha : a%2=0) : ¬R L a (3*a) := by
  rw [evenR law pa (by omega) ha (by omega),show 3*a=2*a+a by omega,
    add law pa (by omega)]
  exact fun no => no (ratio law pa (by decide) (by decide))

/-- For a suitable short offset, the two-heap game with 2x is winning. -/
theorem short (law : IsPSet L) (lo : 6≤x) (hx : x%2=0) :
    ∃ t : ℕ, 0<t ∧ t<x ∧ t%2=0 ∧ pair (2*x) t ∉ L := by
  by_cases h : x%4=2
  · refine ⟨4,by decide,by omega,by decide,?_⟩
    have pos : 0<2*(x/4) := by omega
    rw [show 2*x=2*(x/4)*4+4 by omega,PairWindow.subtract law _ 4
      (by omega) (by decide),PairWindow.swap]
    exact fun no => no (ratio law (by decide) pos (by omega))
  by_cases j : x%8=4
  · refine ⟨8,by decide,by omega,by decide,?_⟩
    have pos : 0<2*(x/8) := by omega
    rw [show 2*x=2*(x/8)*8+8 by omega,PairWindow.subtract law _ 8
      (by omega) (by decide),PairWindow.swap]
    exact fun no => no (ratio law (by decide) pos (by omega))
  let d:=2*(x/8)
  have x4 : x=4*d := by unfold d; omega
  have pd : 0<d := by omega
  refine ⟨3*d,by omega,by omega,by unfold d;omega,?_⟩
  rw [show 2*x=(2*d+3*d)+3*d by omega,
    PairWindow.subtract law _ (3*d) (by omega) (by omega),
    PairWindow.subtract law _ (3*d) (by omega) (by omega),
    PairWindow.swap,show 3*d=d+2*d by omega,
    PairWindow.subtract law d (2*d) pd (by omega)]
  intro no
  apply no
  intro no'
  exact no' (ratio law pd (by decide) (by decide))

theorem starter (law : IsPSet L) (lo : 6≤x) (hx : x%2=0) :
    ∃ m : ℕ, 6*x < m ∧ m < 7*x ∧ m%2=0 ∧ R L (2*x) m := by
  obtain ⟨t,pt,lt,et,miss⟩ := short law lo hx
  refine ⟨6*x+t,by omega,by omega,by omega,?_⟩
  rw [evenR law (by omega) (by omega) (by omega) (by omega),
    show 6*x+t=t+2*x+2*x+2*x by omega,add law (by omega) (by omega),
    add law (by omega) (by omega),add law (by omega) pt]
  exact fun g => g miss

#print axioms short
#print axioms starter
end BCert.Magnify
