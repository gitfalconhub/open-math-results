import Row12Defs

/-! Exact move enumeration for the 1,2 rows. -/
namespace BCert.Row12
open Multiset
variable {L : Set Pos} {x y : ℕ}

theorem banF (law : IsPSet L) (f : F L x y) : ¬P L x y := by
  intro h
  apply (law _).mp h _ _ f
  rw [cons_swap x 2,cons_swap y 2]
  refine ⟨2,1,cons_le_cons _ (singleton_le.mpr (by simp)),by decide,by decide,?_⟩
  rw [if_neg (by decide : (2:ℕ) ≠ 1),erase_cons_head]
  rw [cons_swap x 1,cons_swap y 1]

theorem fullRule (law : IsPSet L) (hx : 2<x) (hy : x<y) :
    P L x y ↔ ¬P L (x-2) y ∧ ¬P L (x-1) y ∧ ¬F L x y ∧
      ¬P L x (y-x) ∧ ¬P L x (y-2) ∧ ¬P L x (y-1) := by
  have M := large_moves y [x,2,1] (by simp;omega) (by simp;omega) (by omega)
  have A : 1<x := by omega
  have Y : children [x,2,1] = [[x-2,2,1],[x-1,2,1],[1,x,1]] := by
    simp [children,picks,play,max_eq_left hx.le,min_eq_right hx.le,hx.ne',
      max_eq_left A.le,min_eq_right A.le,A.ne']
  have R : (↑[y,1,x,1] : Pos) = y ::ₘ x ::ₘ 1 ::ₘ 1 ::ₘ 0 := by
    change y ::ₘ 1 ::ₘ x ::ₘ 1 ::ₘ 0 = _
    rw [cons_swap 1 x]
  change (↑[y,x,2,1] : Pos) ∈ L ↔ _
  rw [law]
  constructor
  · intro H
    refine ⟨H _ ((M _).mpr (Or.inl ⟨[x-2,2,1],by simp [Y],rfl⟩)),
      H _ ((M _).mpr (Or.inl ⟨[x-1,2,1],by simp [Y],rfl⟩)),
      H _ ((M _).mpr (Or.inl ⟨[1,x,1],by simp [Y],R⟩)),
      H _ ((M _).mpr (Or.inr ⟨x,by simp,rfl⟩)),
      H _ ((M _).mpr (Or.inr ⟨2,by simp,rfl⟩)),
      H _ ((M _).mpr (Or.inr ⟨1,by simp,rfl⟩))⟩
  · rintro ⟨b,c,d,e,f,g⟩ t ht
    rcases (M t).mp ht with ⟨q,m,rfl⟩|⟨a,m,rfl⟩
    · rw [Y] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact b
      · exact c
      rw [R]
      exact d
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl
      · exact e
      · exact f
      exact g

#print axioms banF
#print axioms fullRule
end BCert.Row12
