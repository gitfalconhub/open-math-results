import WarmRows
import TwinEdges

/-!
Discharge the small table rules from the game itself, including
deletion at equality. The missing heap is represented by zero.
-/
namespace BCert.Row12.Warm
open Multiset BCert.Warm
variable {L : Set Pos} {x y : ℕ}

def cell (L : Set Pos) (x y : ℕ) : Prop :=
  if x=0 then y%4=0 else if y=0 then x%4=0 else P L x y

theorem exchange (L : Set Pos) (x y : ℕ) : P L x y ↔ P L y x := by
  unfold P
  rw [cons_swap y x]

theorem nonzero (L : Set Pos) (hx : 0<x) (hy : 0<y) :
    cell L x y ↔ P L x y := by
  simp [cell,hx.ne',hy.ne']

theorem swap (L : Set Pos) (x y : ℕ) : cell L x y ↔ cell L y x := by
  by_cases a : x=0
  · subst x
    by_cases b : y=0 <;> simp [cell,b]
  by_cases b : y=0
  · simp [cell,a,b]
  simp [cell,a,b,exchange L x y]

theorem oneAsF (L : Set Pos) (y : ℕ) : P L 1 y ↔ F L 2 y := by
  unfold P F
  rw [cons_swap 1 2]

theorem permitted (law : IsPSet L) (px : 0<x) (le : x≤y) :
    ¬F L x y ↔ BCert.Warm.Accept x y := by
  unfold BCert.Warm.Accept
  by_cases h : x%2=y%2
  · exact iff_of_true (same law px (by omega) h) (Or.inl h)
  by_cases ev : x%2=0
  · rw [mixed law px ev (by omega)]
    omega
  rw [swapF,mixed law (by omega) (by omega) (by omega),Nat.div_eq_of_lt (by omega)]
  omega

/- For the duplicate heap 2, this is the move enumeration from Row12Base. -/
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

private theorem deletion (law : IsPSet L) (hy : 0<y) :
    BacherTriple.tri 1 2 y ∈ L ↔ y%4=0 := by
  rw [BacherTriple.triple_outcome law (by decide) hy]
  by_cases ev : y%2=0
  · obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero ev
    rw [hj]
    have G := PairWindow.scaled_pair law (by decide : 0<2) (by omega : 0<j)
    rw [Nat.mul_comm j 2] at G
    have g : BacherTriple.du 2 (2*j) ∈ L ↔ j%2=0 := by
      simpa [PairWindow.pair,BacherTriple.du] using G
    rw [g]
    omega
  omega

private theorem diagonal (law : IsPSet L) (hx : 2<x) :
    P L x x ↔ BacherTriple.tri 1 2 x ∉ L ∧ ¬P L x (x-2) ∧ ¬P L x (x-1) := by
  have h : 1<x := by omega
  have c : children [x,x,2,1] = [[x,2,1],[x-2,x,2,1],[x-1,x,2,1],
      [x-2,x,2,1],[x-1,x,2,1],[1,x,x,1]] := by
    simp [children,picks,play,max_eq_left hx.le,min_eq_right hx.le,hx.ne',
      max_eq_left h.le,min_eq_right h.le,h.ne']
  have a : (↑[x,2,1] : Pos) = BacherTriple.tri 1 2 x := by
    change x ::ₘ 2 ::ₘ 1 ::ₘ 0 = 1 ::ₘ 2 ::ₘ x ::ₘ 0
    rw [cons_swap 2 1,cons_swap x 1,cons_swap x 2]
  have z : (↑[1,x,x,1] : Pos) = x ::ₘ x ::ₘ 1 ::ₘ 1 ::ₘ 0 := by
    change 1 ::ₘ x ::ₘ x ::ₘ 1 ::ₘ 0 = _
    rw [cons_swap 1 x,cons_swap 1 x]
  change (↑[x,x,2,1] : Pos) ∈ L ↔ _
  rw [law]
  have m := move_iff [x,x,2,1] (by simp;omega)
  constructor
  · intro p
    refine ⟨p _ ((m _).mpr ⟨[x,2,1],by simp [c],a⟩),?_,?_⟩
    · exact p _ ((m _).mpr ⟨[x-2,x,2,1],by simp [c],rfl⟩)
    · exact p _ ((m _).mpr ⟨[x-1,x,2,1],by simp [c],rfl⟩)
  rintro ⟨e,f,g⟩ t mt
  obtain ⟨l,ml,rfl⟩ := (m t).mp mt
  rw [c] at ml
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ml
  rcases ml with rfl|rfl|rfl|rfl|rfl|rfl
  · rwa [a]
  · exact f
  · exact g
  · exact f
  · exact g
  rw [z]
  exact same law (by omega : 0<x) (by omega : 0<x) rfl

private theorem two (law : IsPSet L) : P L 2 2 := by
  change (↑[2,2,2,1] : Pos) ∈ L
  apply (law _).mpr
  intro t mt
  obtain ⟨l,ml,rfl⟩ := (move_iff [2,2,2,1] (by decide) t).mp mt
  have c : children [2,2,2,1] = [[2,2,1],[2,2,1],[1,2,2,1],
    [2,2,1],[1,2,2,1],[1,2,2,1]] := by decide
  have q : l=[2,2,1] ∨ l=[1,2,2,1] := by rw [c] at ml;simp at ml;tauto
  rcases q with rfl|rfl
  · change 2 ::ₘ 2 ::ₘ 1 ::ₘ 0 ∉ L
    rw [cons_swap 2 1,cons_swap 2 1]
    exact fun h => (by decide : ¬ (2:ℕ)%4=0) ((deletion law (by decide : 0<2)).mp h)
  change 1 ::ₘ 2 ::ₘ 2 ::ₘ 1 ::ₘ 0 ∉ L
  rw [cons_swap 1 2,cons_swap 1 2]
  exact same law (by decide : 0<2) (by decide : 0<2) rfl

theorem laws (law : IsPSet L) : Laws (cell L) := by
  refine ⟨swap L,?_⟩
  intro x y le
  unfold Outcome
  by_cases a : x=0
  · simp [a,cell]
  have py : 0<y := by omega
  rw [nonzero L (by omega) py]
  by_cases b : x=1
  · subst x
    rw [if_pos (by decide),oneAsF]
    by_cases e : y%2=0
    · exact iff_of_false (same law (by decide) py (by omega)) (by omega)
    rw [mixed law (by decide) (by decide) (by omega)]
    omega
  rw [if_neg (by omega)]
  by_cases c : x=2
  · subst x
    by_cases d : y=2
    · subst y
      rw [nonzero L (by decide : 0<2-1) (by decide : 0<2),swap L 2 (2-1)]
      have f : ¬cell L 1 2 := by
        rw [nonzero L (by decide) (by decide),oneAsF]
        exact same law (by decide) (by decide) rfl
      have z : ¬cell L 0 2 := by simp [cell]
      exact iff_of_true (two law) ⟨Or.inl rfl,
        fun h => f ((nonzero L (by decide) (by decide)).mpr h),z,f,by simp [cell],by simp [cell]⟩
    rw [baseRule law (by omega),deletion law py,← permitted law (by decide) le,
      nonzero L (by decide : 0<2-1) py,show 2-1=1 by decide,oneAsF,
      show 2-2=0 by decide,show cell L 0 y ↔ y%4=0 by simp [cell],
      nonzero L (by decide : 0<2) (by omega : 0<y-1),
      nonzero L (by decide : 0<2) (by omega : 0<y-2)]
    tauto
  have gx : 2<x := by omega
  rw [nonzero L (by omega : 0<x-1) py, nonzero L (by omega : 0<x-2) py,
    nonzero L (by omega : 0<x) (by omega : 0<y-1),
    nonzero L (by omega : 0<x) (by omega : 0<y-2)]
  by_cases d : x=y
  · subst y
    rw [diagonal law gx,deletion law (by omega),exchange L (x-1) x,exchange L (x-2) x,
      Nat.sub_self,show cell L x 0 ↔ x%4=0 by simp [cell,show x≠0 by omega],
      iff_true_intro (show BCert.Warm.Accept x x from Or.inl rfl)]
    tauto
  rw [fullRule law gx (by omega),← permitted law (by omega) le,
    nonzero L (by omega : 0<x) (by omega : 0<y-x)]
  tauto

theorem anchors (law : IsPSet L) :
    E L 10 58 ∧ E L 14 110 ∧ H L 14 108 := by
  have h := BCert.Warm.anchors (laws law)
  simp only [cell,if_neg (by decide : (20:ℕ) ≠ 0),if_neg (by decide : (28:ℕ) ≠ 0),
    if_neg (by decide : (116:ℕ) ≠ 0),if_neg (by decide : (220:ℕ) ≠ 0),
    if_neg (by decide : (217:ℕ) ≠ 0)] at h
  exact h

#print axioms laws
#print axioms anchors
end BCert.Row12.Warm
