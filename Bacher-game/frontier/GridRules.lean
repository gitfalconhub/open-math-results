import GridHeaps

namespace BCert.GridProof
open Multiset

/-! Exact local tests for all three tables, including their zeroth
rows and columns. -/
abbrev Grid := Nat → Nat → Prop

def value (L : Set Pos) (s : Pos) (x y : Nat) := put x (put y s) ∈ L

def cross (f : Grid) (x y : Nat) :=
  (0<y ∧ y≤x ∧ f (x-y) y) ∨ (0<x ∧ x≤y ∧ f x (y-x))

def take (f : Grid) (d x y : Nat) :=
  (d ≤ x ∧ f (x-d) y) ∨ (d ≤ y ∧ f x (y-d))

def direct (f : Grid) (x y : Nat) := cross f x y ∨ take f 1 x y

def single (L : Set Pos) (s : Pos) (x y : Nat) :=
  ∃ t, uses x s t ∧ put y t ∈ L

variable {L : Set Pos} {s : Pos} {x y : Nat}

theorem opposed (law : IsPSet L) (w : Pos) :
    w ∈ L ↔ ¬∃ t, Move w t ∧ t ∈ L := by
  rw [law]
  simp

theorem across : (∃ t, touch x y s t ∧ t ∈ L) ↔ cross (value L s) x y := by
  constructor
  · rintro ⟨_,(⟨a,b,rfl⟩|⟨a,b,rfl⟩),m⟩
    · refine .inl ⟨a,b,?_⟩
      rw [value,show put y s = y ::ₘ s by simp [put,show y≠0 by omega]]
      exact m
    refine .inr ⟨a,b,?_⟩
    rw [value,swap x,show put x s = x ::ₘ s by simp [put,show x≠0 by omega]]
    exact m
  rintro (⟨a,b,m⟩|⟨a,b,m⟩)
  · rw [value,show put y s = y ::ₘ s by simp [put,show y≠0 by omega]] at m
    exact ⟨_,.inl ⟨a,b,rfl⟩,m⟩
  rw [value,swap x,show put x s = x ::ₘ s by simp [put,show x≠0 by omega]] at m
  exact ⟨_,.inr ⟨a,b,rfl⟩,m⟩

theorem basic (law : IsPSet L) (s : Pos) (x y : Nat) :
    value L s x y ↔ ¬(cross (value L s) x y ∨ single L s x y ∨ single L s y x ∨
      ∃ v, Move s v ∧ value L v x y) := by
  rw [show value L s x y = (put x (put y s) ∈ L) by rfl,opposed law,←across]
  apply not_congr
  constructor
  · rintro ⟨t,h,m⟩
    rcases (unfold_move _ _ _ _).mp h with q|⟨v,k,rfl⟩|⟨v,k,rfl⟩|⟨v,k,rfl⟩
    · exact .inl ⟨_,q,m⟩
    · exact .inr (.inl ⟨_,k,m⟩)
    · exact .inr (.inr (.inl ⟨_,k,m⟩))
    exact .inr (.inr (.inr ⟨_,k,m⟩))
  rintro (⟨_,q,m⟩|⟨_,k,m⟩|⟨_,k,m⟩|⟨_,k,m⟩)
  · exact ⟨_,(unfold_move _ _ _ _).mpr (.inl q),m⟩
  · exact ⟨_,(unfold_move _ _ _ _).mpr (.inr (.inl ⟨_,k,rfl⟩)),m⟩
  · exact ⟨_,(unfold_move _ _ _ _).mpr (.inr (.inr (.inl ⟨_,k,rfl⟩))),m⟩
  exact ⟨_,(unfold_move _ _ _ _).mpr (.inr (.inr (.inr ⟨_,k,rfl⟩))),m⟩

theorem at_one (law : IsPSet L) (x y : Nat) :
    value L one x y ↔ ¬direct (value L one) x y := by
  rw [basic law]
  simp only [single,use_one,move_one,false_and,exists_const,or_false,and_assoc,
    exists_and_left,exists_eq_left,direct,take,value]
  rw [swap y (x-1)]

theorem at_two (law : IsPSet L) (x y : Nat) :
    value L two x y ↔ ¬(direct (value L two) x y ∨ value L one x y) := by
  rw [basic law]
  simp only [single,use_two,move_two,and_assoc,
    exists_and_left,exists_eq_left,direct,take,value,or_assoc]
  rw [swap y (x-1)]

theorem at_seed (law : IsPSet L) (x y : Nat) :
    value L seed x y ↔ ¬(direct (value L seed) x y ∨
      take (value L seed) 2 x y ∨ value L two x y) := by
  rw [basic law]
  simp only [single,use_seed,move_seed,or_and_right,and_assoc,exists_or,
    exists_and_left,exists_eq_left,direct,take,value]
  rw [swap y (x-1),swap y (x-2),swap y x]
  grind only

#print axioms at_one
#print axioms at_two
#print axioms at_seed
end BCert.GridProof
