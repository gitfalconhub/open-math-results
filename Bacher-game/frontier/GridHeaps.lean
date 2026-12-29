import GridMoves

namespace BCert.GridProof
open Multiset

/-! The three arrays have fixed leading heaps 1, then 1 and 1,
then 1 and 2. Each entry may have two optional further heaps. -/

def one : Pos := 1 ::ₘ 0
def two : Pos := 1 ::ₘ one
def seed : Pos := 2 ::ₘ one

variable {x y : Nat} {s t : Pos}

theorem empty (t : Pos) : ¬ Move 0 t := by
  intro v
  obtain ⟨_,_,_,a,_⟩ := move_pair.mp v
  have e := congrArg Multiset.card a
  simp at e

theorem no_use (x : Nat) (t : Pos) : ¬ uses x 0 t := by
  rintro ⟨_,_,a,_⟩
  have e := congrArg Multiset.card a
  simp at e

theorem touch_one (x : Nat) (s t : Pos) :
    touch x 1 s t ↔ (1 ≤ x ∧ t = put (x-1) (1 ::ₘ s)) := by
  constructor
  · rintro (⟨_,h,e⟩|⟨a,b,e⟩)
    · exact ⟨h,e⟩
    have hx : x=1 := by omega
    subst x
    exact ⟨by decide,e⟩
  exact fun h => .inl ⟨by decide,h⟩

theorem touch_two (x : Nat) (s t : Pos) :
    touch x 2 s t ↔ (2 ≤ x ∧ t = put (x-2) (2 ::ₘ s)) ∨
      (x=1 ∧ t = put x (1 ::ₘ s)) := by
  constructor
  · rintro (⟨_,h,e⟩|⟨a,b,e⟩)
    · exact .inl ⟨h,e⟩
    rcases (show x=1 ∨ x=2 by omega) with v|v
    · subst x; exact .inr ⟨rfl,e⟩
    subst x; exact .inl ⟨by decide,e⟩
  rintro (h|⟨rfl,e⟩)
  · exact .inl ⟨by decide,h⟩
  exact .inr ⟨by decide,by decide,e⟩

theorem use_one (x : Nat) (t : Pos) :
    uses x one t ↔ 1 ≤ x ∧ t=put (x-1) one := by
  change uses x (put 1 0) t ↔ _
  rw [uses_put,touch_one]
  simp only [no_use,false_and,exists_const,or_false]
  rfl

theorem use_two (x : Nat) (t : Pos) :
    uses x two t ↔ 1 ≤ x ∧ t=put (x-1) two := by
  change uses x (put 1 one) t ↔ _
  rw [uses_put,touch_one]
  constructor
  · rintro (v|⟨u,h,rfl⟩)
    · exact v
    rcases (use_one _ _).mp h with ⟨a,rfl⟩
    exact ⟨a,swap 1 _ one⟩
  exact Or.inl

theorem use_seed (x : Nat) (t : Pos) :
    uses x seed t ↔ (1 ≤ x ∧ t=put (x-1) seed) ∨
      (2 ≤ x ∧ t=put (x-2) seed) ∨ (x=1 ∧ t=put x two) := by
  change uses x (put 2 one) t ↔ _
  rw [uses_put,touch_two]
  constructor
  · rintro (v|⟨u,h,rfl⟩)
    · exact .inr v
    rcases (use_one _ _).mp h with ⟨a,rfl⟩
    exact .inl ⟨a,swap 2 _ one⟩
  rintro (⟨h,rfl⟩|v)
  · exact .inr ⟨_,(use_one _ _).mpr ⟨h,rfl⟩,swap _ 2 one⟩
  exact .inl v

theorem move_one (t : Pos) : ¬Move one t := by
  change ¬ Move (put 1 0) t
  simp [move_put,no_use,empty]

theorem move_two (t : Pos) : Move two t ↔ t=one := by
  change Move (put 1 one) t ↔ _
  rw [move_put,use_one]
  simp [move_one,put]

theorem move_seed (t : Pos) : Move seed t ↔ t=two := by
  change Move (put 2 one) t ↔ _
  rw [move_put,use_one]
  simp [move_one]
  rfl

theorem unfold_move (x y : Nat) (s t : Pos) :
    Move (put x (put y s)) t ↔
      touch x y s t ∨ (∃ u, uses x s u ∧ t=put y u) ∨
        (∃ u, uses y s u ∧ t=put x u) ∨
        ∃ u, Move s u ∧ t=put x (put y u) := by
  rw [move_put,uses_put]
  constructor
  · rintro (h|⟨u,k,rfl⟩)
    · exact h.elim Or.inl (fun q => .inr (.inl q))
    rcases (move_put _ _ _).mp k with v | ⟨z,w,rfl⟩
    · exact .inr (.inr (.inl ⟨_,v,rfl⟩))
    exact .inr (.inr (.inr ⟨_,w,rfl⟩))
  rintro (h|h|⟨_,v,rfl⟩|⟨_,w,rfl⟩)
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨_,(move_put _ _ _).mpr (.inl v),rfl⟩
  exact .inr ⟨_,(move_put _ _ _).mpr (.inr ⟨_,w,rfl⟩),rfl⟩

#print axioms use_seed
#print axioms unfold_move
end BCert.GridProof
