import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/- Roland Bacher, MathOverflow 401753. The definitions follow
   Sudharsan Rajendiran's formal statement of the game. -/
namespace BacherUnits
open Multiset
abbrev Pos := Multiset ℕ
def play (s : Pos) (a b : ℕ) : Pos :=
  if a = b then s.erase a else (a-b) ::ₘ s.erase a
def Move (s t : Pos) : Prop :=
  ∃ a b : ℕ, a ::ₘ b ::ₘ 0 ≤ s ∧ 0 < b ∧ b ≤ a ∧ t = play s a b
def IsPSet (L : Set Pos) : Prop :=
  ∀ s, s ∈ L ↔ ∀ t, Move s t → t ∉ L
def plus (s : Pos) := 1 ::ₘ 1 ::ₘ s

variable {s t : Pos}
private theorem stay (h : Move s t) (one : 1 ∈ s) : 1 ∈ t := by
  obtain ⟨a,b,hab,hb,hle,rfl⟩ := h
  have ha : a ∈ s := mem_of_le hab (by simp)
  have keep : 1 ∈ s.erase a := by
    by_cases e : a=1
    · subst a
      obtain rfl : b=1 := by omega
      obtain ⟨m,hm⟩ := le_iff_exists_add.mp hab
      simp [hm]
    exact (mem_erase_of_ne (Ne.symm e)).mpr one
  unfold play
  split <;> simp [keep]

private theorem decreases (h : Move s t) : t.sum < s.sum := by
  obtain ⟨a,b,hab,hb,hle,rfl⟩ := h
  have ha : a ∈ s := mem_of_le hab (by simp)
  have e := congrArg Multiset.sum (cons_erase ha)
  rw [sum_cons] at e
  unfold play
  split
  · omega
  · rw [sum_cons]; omega

private theorem playLift {a b : ℕ} (ha : a ∈ s) :
    play (plus s) a b = plus (play s a b) := by
  have E : (plus s).erase a = plus (s.erase a) := by
    have h : plus s = a ::ₘ plus (s.erase a) := by
      unfold plus
      rw [cons_swap a 1, cons_swap a 1, cons_erase ha]
    rw [h,erase_cons_head]
  unfold play
  rw [E]
  split
  · rfl
  · unfold plus
    rw [cons_swap (a-b) 1, cons_swap (a-b) 1]

private theorem liftMove (h : Move s t) : Move (plus s) (plus t) := by
  obtain ⟨a,b,hab,hb,hle,rfl⟩ := h
  exact ⟨a,b,hab.trans ((le_cons_self _ _).trans (le_cons_self _ _)),hb,hle,
    (playLift (mem_of_le hab (by simp))).symm⟩

private theorem casesMove (one : 1 ∈ s) (h : Move (plus s) t) :
    t = 1 ::ₘ s ∨ ∃ q, Move s q ∧ t = plus q := by
  obtain ⟨a,b,hab,hb,hle,rfl⟩ := h
  by_cases ea : a = 1
  · have eb : b=1 := by omega
    left
    simp [play,plus,ea,eb]
  have ha : a ∈ s := by
    have hm : a ∈ plus s := mem_of_le hab (by simp)
    simpa [plus,ea] using hm
  have ab : a ::ₘ b ::ₘ 0 ≤ s := by
    by_cases eb : b=1
    · subst b
      have hm := (mem_erase_of_ne (Ne.symm ea)).mpr one
      have g : (1 : ℕ) ::ₘ 0 ≤ s.erase a := by simpa using hm
      exact (cons_erase ha) ▸ (cons_le_cons a g)
    have no : 1 ∉ (a ::ₘ b ::ₘ (0:Pos)) := by simp [Ne.symm ea,Ne.symm eb]
    exact (le_cons_of_notMem no).mp ((le_cons_of_notMem no).mp hab)
  exact Or.inr ⟨play s a b, ⟨a,b,ab,hb,hle,rfl⟩,playLift ha⟩

theorem two_units {L : Set Pos} (law : IsPSet L) (p : Pos) (one : 1 ∈ p) :
    plus p ∈ L ↔ p ∈ L := by
  induction p using WellFounded.induction (measure (fun q : Pos => q.sum)).wf with
  | h p ih =>
    constructor
    · intro hp
      apply (law p).mpr
      intro q m hq
      exact (law _).mp hp _ (liftMove m) ((ih q (decreases m) (stay m one)).mpr hq)
    · intro hp
      apply (law _).mpr
      intro t ht htP
      rcases casesMove one ht with rfl | ⟨q,m,rfl⟩
      · have del : Move (1 ::ₘ p) p := by
          refine ⟨1,1,cons_le_cons 1 ?_,by decide,le_rfl,by simp [play]⟩
          simpa using one
        exact (law _).mp htP _ del hp
      · exact (law _).mp hp _ m ((ih q (decreases m) (stay m one)).mp htP)

#print axioms two_units
end BacherUnits
