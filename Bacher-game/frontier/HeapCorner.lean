import Row12Base

/-! The equal-pile and triangular cases of the actual rules.
The move subtracting two equal heaps removes one copy. -/
namespace BCert.Row12.Triangle
open Multiset
variable {L : Set Pos} {x i j : ℕ}


theorem duplicate (law : IsPSet L) (h : 2<x) :
    P L x x ↔ ¬P L (x-2) x ∧ ¬P L (x-1) x ∧ BacherTriple.tri 1 2 x ∉ L := by
  have h1 : 1<x := by omega
  have a : children [x,x,2,1] =
      [[x,2,1],[x-2,x,2,1],[x-1,x,2,1],[x-2,x,2,1],[x-1,x,2,1],[1,x,x,1]] := by
    simp [children,picks,play,max_eq_left h.le,min_eq_right h.le,h.ne',
      max_eq_left h1.le,min_eq_right h1.le,h1.ne']
  have t : (↑[x,2,1] : Pos) = BacherTriple.tri 1 2 x := by
    change x ::ₘ 2 ::ₘ 1 ::ₘ 0 = 1 ::ₘ 2 ::ₘ x ::ₘ 0
    rw [cons_swap 2 1,cons_swap x 1,cons_swap x 2]
  have f : (↑[1,x,x,1] : Pos) = x ::ₘ x ::ₘ 1 ::ₘ 1 ::ₘ 0 := by
    change 1 ::ₘ x ::ₘ x ::ₘ 1 ::ₘ 0 = _
    rw [cons_swap 1 x,cons_swap 1 x]
  have b (u : ℕ) : (↑[u,x,2,1] : Pos) = x ::ₘ u ::ₘ 2 ::ₘ 1 ::ₘ 0 := cons_swap u x (2 ::ₘ 1 ::ₘ 0)
  have m := move_iff [x,x,2,1] (by simp;omega)
  change (↑[x,x,2,1] : Pos) ∈ L ↔ _
  rw [law]
  constructor
  · intro w
    refine ⟨w _ ((m _).mpr ⟨[x-2,x,2,1],by simp [a],b _⟩),
      w _ ((m _).mpr ⟨[x-1,x,2,1],by simp [a],b _⟩),
      w _ ((m _).mpr ⟨[x,2,1],by simp [a],t⟩)⟩
  rintro ⟨u,v,z⟩ s p
  obtain ⟨q,g,rfl⟩ := (m s).mp p
  rw [a] at g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl|rfl|rfl|rfl|rfl
  · rwa [t]
  · rw [b];exact u
  · rw [b];exact v
  · rw [b];exact u
  · rw [b];exact v
  rw [f]
  exact same law (by omega) (by omega) rfl

theorem cornerE (law : IsPSet L) (hi : 2 ≤ i) :
    E L i i ↔ i%2=1 ∧ ¬E L (i-1) i := by
  have y : BacherTriple.tri 1 2 (2*i) ∈ L ↔ i%2=0 := by
    rw [BacherTriple.triple_outcome law (by decide) (by omega)]
    have g := PairWindow.scaled_pair law (by decide : 0<2) (by omega : 0 < i)
    rw [Nat.mul_comm i 2] at g
    simpa [PairWindow.pair,BacherTriple.du] using g
  unfold E
  rw [duplicate law (by omega),y,show 2*i-2=2*(i-1) by omega,
    show 2*i-1=2*(i-1)+1 by omega]
  exact ⟨fun h => ⟨by have := h.2.2;omega,h.1⟩,fun h =>
    ⟨h.2,mixedBan law (by omega) (by omega),by have := h.1;omega⟩⟩

theorem cornerD (law : IsPSet L) (hi : 2 ≤ i) :
    D L i i ↔ ¬D L (i-1) i ∧ ¬H L i i := by
  have y : BacherTriple.tri 1 2 (2*i+1) ∉ L := by
    rw [BacherTriple.triple_outcome law (by decide) (by omega)]
    rintro (h|h)
    · omega
    omega
  unfold D H
  rw [duplicate law (by omega),show 2*i+1-2=2*(i-1)+1 by omega,Nat.add_sub_cancel]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,y⟩⟩

#print axioms duplicate
#print axioms cornerE
#print axioms cornerD
end BCert.Row12.Triangle
