import Row12Rules
import RatioPass
import BacherTriple

/-! The initial row has a double 2, which changes the deletion option. -/
namespace BCert.Row12
open Multiset
variable {L : Set Pos} {j y : ℕ}

private theorem baseRule (law : IsPSet L) (hy : 2<y) :
    P L 2 y ↔ BacherTriple.tri 1 2 y ∉ L ∧ ¬F L 2 y ∧ ¬P L 2 (y-2) ∧ ¬P L 2 (y-1) := by
  have M := large_moves y [2,2,1] (by simp) (by simp;omega) (by omega)
  have Y : children [2,2,1] = [[2,1],[1,2,1],[1,2,1]] := by decide
  have R : (↑[y,1,2,1] : Pos) = y ::ₘ 2 ::ₘ 1 ::ₘ 1 ::ₘ 0 := by
    change y ::ₘ 1 ::ₘ 2 ::ₘ 1 ::ₘ 0 = _
    rw [cons_swap 1 2]
  have A : (↑[y,2,1] : Pos) = BacherTriple.tri 1 2 y := by
    change y ::ₘ 2 ::ₘ 1 ::ₘ 0 = 1 ::ₘ 2 ::ₘ y ::ₘ 0
    rw [cons_swap 2 1,cons_swap y 1,cons_swap y 2]
  change (↑[y,2,2,1] : Pos) ∈ L ↔ _
  rw [law]
  constructor
  · intro H
    exact ⟨H _ ((M _).mpr (Or.inl ⟨[2,1],by simp [Y],A⟩)),
      H _ ((M _).mpr (Or.inl ⟨[1,2,1],by simp [Y],R⟩)),
      H _ ((M _).mpr (Or.inr ⟨2,by simp,rfl⟩)),
      H _ ((M _).mpr (Or.inr ⟨1,by simp,rfl⟩))⟩
  · rintro ⟨b,c,d,e⟩ t ht
    rcases (M t).mp ht with ⟨q,m,rfl⟩|⟨a,m,rfl⟩
    · rw [Y] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at m
      rcases m with rfl|rfl
      · rw [A]
        exact b
      rw [R]
      exact c
    · simp only [List.mem_cons,List.not_mem_nil,or_false,or_self_left] at m
      rcases m with rfl|rfl
      · exact d
      exact e

private theorem delete_two (law : IsPSet L) (hj : 0<j) :
    BacherTriple.tri 1 2 (2*j) ∈ L ↔ j%2=0 := by
  rw [BacherTriple.triple_outcome law (by decide) (by omega)]
  have G := PairWindow.scaled_pair law (by decide : 0<2) hj
  rw [Nat.mul_comm j 2] at G
  simpa [PairWindow.pair,BacherTriple.du] using G

private theorem evenE (law : IsPSet L) (hj : 1<j) (ev : j%2=0) : ¬E L 1 j := by
  intro h
  exact ((baseRule law (show 2<2*j by omega)).mp h).1 ((delete_two law (by omega)).mpr ev)

private theorem oddE (law : IsPSet L) (hj : 2<j) (od : j%2=1) : E L 1 j := by
  apply (baseRule law (show 2<2*j by omega)).mpr
  rw [delete_two law (by omega),show 2*j-2=2*(j-1) by omega,show 2*j-1=2*(j-1)+1 by omega]
  exact ⟨by omega,same law (by omega) (by omega) (by omega),
    evenE law (by omega : 1<j-1) (by omega),
    evenBan law (by decide : 0<1) (j:=j-1) (by simp;omega)⟩

private theorem noH (law : IsPSet L) (hj : 2<j) : ¬H L 1 j := by
  by_cases ev : j%2=0
  · exact evenBan law (by decide) (by simpa)
  intro h
  have G := ((baseRule law (show 2<2*j+1 by omega)).mp h).2.2.2
  rw [Nat.add_sub_cancel] at G
  exact G (oddE law hj (by omega))

private theorem oddOption (law : IsPSet L) (j : ℕ) :
    P L 1 (2*j+1) ↔ j%2=0 := by
  have eq : P L 1 (2*j+1) ↔ F L 2 (2*j+1) := by
    unfold P F
    rw [cons_swap 1 2]
  rw [eq,mixed law (by decide) (by decide) (by omega),
    show (2*j+1)/2=j by omega]

private theorem evenD (law : IsPSet L) (hj : 1<j) (ev : j%2=0) : ¬D L 1 j := by
  intro h
  exact ((fullRule law (by decide : 2<3) (show 3<2*j+1 by omega)).mp h).1
    ((oddOption law j).mpr ev)

private theorem oddD (law : IsPSet L) (hj : 2<j) (od : j%2=1) : D L 1 j := by
  apply (fullRule law (by decide : 2<3) (show 3<2*j+1 by omega)).mpr
  rw [show 3-2=1 by decide,oddOption law,
    show 2*j+1-3=2*(j-1) by omega,show 2*j+1-2=2*(j-1)+1 by omega,
    show 2*j+1-1=2*j by omega]
  exact ⟨by omega,noH law hj,same law (by omega) (by omega) (by omega),
    mixedBan law (by decide : 0<1) (by omega : 1<j-1),
    evenD law (by omega : 1<j-1) (by omega),
    mixedBan law (by decide : 0<1) (by omega : 1<j)⟩

theorem base12 (law : IsPSet L) (hj : T 1 ≤ j) : Phase L 1 j := by
  have big : 2<j := lt_of_lt_of_le (by decide : 2<T 1) hj
  rw [Phase,if_pos (by decide)]
  refine ⟨⟨?_,oddE law big⟩,⟨?_,oddD law big⟩,noH law big⟩
  · intro h
    by_contra z
    exact evenE law (by omega) (by omega) h
  · intro h
    by_contra z
    exact evenD law (by omega) (by omega) h

#print axioms base12
end BCert.Row12
