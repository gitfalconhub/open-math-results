import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
Executable legal moves for Roland Bacher's game, MathOverflow 401753.
The multiset definitions follow Sudharsan Rajendiran's statement on Left to Solve.
-/

namespace BCert
open Multiset

abbrev Pos := Multiset ℕ

def Move (s t : Pos) : Prop :=
  ∃ a b : ℕ, a ::ₘ b ::ₘ 0 ≤ s ∧ 0 < b ∧ b ≤ a ∧
    t = (if a = b then s.erase a else (a-b) ::ₘ s.erase a)

def IsPSet (L : Set Pos) : Prop :=
  ∀ s, s ∈ L ↔ ∀ t, Move s t → t ∉ L

/-- Each unordered pair of distinct occurrences, one time per choice of indices. -/
def picks : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x :: s => s.map (fun y => (x,y)) ++ picks s

/-- Equal entries remove just one copy. Otherwise only the larger entry changes. -/
def play (s : List ℕ) (a b : ℕ) : List ℕ :=
  if a = b then s.erase a else (a-b) :: s.erase a

def children (s : List ℕ) : List (List ℕ) :=
  (picks s).map fun p => play s (max p.1 p.2) (min p.1 p.2)

private theorem pick_cons (u v x : ℕ) (s : Pos) :
    u ::ₘ v ::ₘ 0 ≤ x ::ₘ s ↔
      (u = x ∧ v ∈ s) ∨ (v = x ∧ u ∈ s) ∨ u ::ₘ v ::ₘ 0 ≤ s := by
  constructor
  · intro h
    by_cases hu : u = x
    · subst x
      exact Or.inl ⟨rfl, by simpa using h⟩
    by_cases hv : v = x
    · subst x
      rw [cons_swap u v] at h
      exact Or.inr (Or.inl ⟨rfl, by simpa using h⟩)
    exact Or.inr (Or.inr ((le_cons_of_notMem (by simp [Ne.symm hu, Ne.symm hv])).mp h))
  · rintro (⟨rfl,h⟩ | ⟨rfl,h⟩ | h)
    · simpa using h
    · rw [cons_swap u v]; simpa using h
    · exact h.trans (le_cons_self _ _)

theorem picks_spec (s : List ℕ) (u v : ℕ) :
    u ::ₘ v ::ₘ 0 ≤ (↑s : Pos) ↔ (u,v) ∈ picks s ∨ (v,u) ∈ picks s := by
  induction s with
  | nil =>
    simp [picks]
    intro h
    have := card_le_card h
    simp at this
  | cons x s ih =>
    change u ::ₘ v ::ₘ 0 ≤ x ::ₘ (↑s : Pos) ↔ _
    rw [pick_cons, ih]
    simp [picks, eq_comm]
    tauto

private theorem mem_children (s : List ℕ) (u v : ℕ) (h : v ≤ u)
    (hab : u ::ₘ v ::ₘ 0 ≤ (↑s : Pos)) : play s u v ∈ children s := by
  unfold children
  rw [List.mem_map]
  rcases (picks_spec s u v).mp hab with m|m
  · exact ⟨(u,v),m, by simp [max_eq_left h, min_eq_right h]⟩
  · exact ⟨(v,u),m, by simp [max_eq_right h, min_eq_left h]⟩

private theorem play_eq (s : List ℕ) (a b : ℕ) :
    (↑(play s a b) : Pos) =
      if a = b then (↑s : Pos).erase a else (a-b) ::ₘ (↑s : Pos).erase a := by
  unfold play
  split <;> rw [coe_erase]
  rfl

theorem move_iff (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) (t : Pos) :
    Move (↑s) t ↔ ∃ q ∈ children s, (↑q : Pos) = t := by
  constructor
  · rintro ⟨a,b,hab,_,hle,rfl⟩
    exact ⟨_,mem_children s _ _ hle hab,play_eq s a b⟩
  · rintro ⟨q,hq,rfl⟩
    obtain ⟨⟨a,b⟩,hp,rfl⟩ := List.mem_map.mp hq
    have sel : max a b ::ₘ min a b ::ₘ 0 ≤ (↑s : Pos) := by
      apply (picks_spec s _ _).mpr
      rcases le_total b a with h|h
      · rw [max_eq_left h, min_eq_right h]; exact Or.inl hp
      · rw [max_eq_right h, min_eq_left h]; exact Or.inr hp
    exact ⟨_,_,sel, hs _ (mem_coe.mp (mem_of_le sel (by simp))), min_le_max, play_eq _ _ _⟩

theorem decreases {s t : Pos} (h : Move s t) : t.sum < s.sum := by
  obtain ⟨a,b,hab,hb,hle,rfl⟩ := h
  have ha : a ∈ s := mem_of_le hab (by simp)
  have e := congrArg Multiset.sum (cons_erase ha)
  rw [sum_cons] at e
  split
  · omega
  · rw [sum_cons]; omega

theorem child_pos {s q : List ℕ} (hs : ∀ a ∈ s, 0 < a) (hq : q ∈ children s) :
    ∀ a ∈ q, 0 < a := by
  obtain ⟨a,b,_,_,hle,eqn⟩ := (move_iff s hs ↑q).mpr ⟨q,hq,rfl⟩
  intro x hx
  have h : x ∈ (↑q : Pos) := mem_coe.mpr hx
  rw [eqn] at h
  split at h
  · exact hs _ (mem_coe.mp (mem_of_mem_erase h))
  · rcases mem_cons.mp h with rfl | hm
    · omega
    · exact hs _ (mem_coe.mp (mem_of_mem_erase hm))

private theorem large_play (x : ℕ) (c : List ℕ) (a b : ℕ) (ha : a < x) :
    (if a = b then (↑(x :: c) : Pos).erase a else (a-b) ::ₘ (↑(x :: c) : Pos).erase a) =
    x ::ₘ (if a = b then (↑c : Pos).erase a else (a-b) ::ₘ (↑c : Pos).erase a) := by
  have h : (↑(x :: c) : Pos).erase a = x ::ₘ (↑c : Pos).erase a := by
    change (x ::ₘ (↑c : Pos)).erase a = _
    exact erase_cons_tail _ (Nat.ne_of_gt ha)
  split
  · exact h
  · rw [h, cons_swap (a-b) x]

theorem large_moves (x : ℕ) (c : List ℕ) (hc : ∀ a ∈ c, 0 < a)
    (big : ∀ a ∈ c, a < x) (hx : 0 < x) (t : Pos) :
    Move (↑(x::c)) t ↔ (∃ q ∈ children c, (↑(x::q) : Pos) = t) ∨
      (∃ a ∈ c, (↑((x-a)::c) : Pos) = t) := by
  have _ := hx
  constructor
  · rintro ⟨a,b,hab,hb,hle,rfl⟩
    change a ::ₘ b ::ₘ 0 ≤ x ::ₘ (↑c : Pos) at hab
    rcases (pick_cons a b x _).mp hab with ⟨e,hm⟩|⟨e,hm⟩|m
    · subst a
      have h := big b (mem_coe.mp hm)
      right
      refine ⟨b,mem_coe.mp hm,?_⟩
      rw [if_neg (Nat.ne_of_gt h)]
      change (x-b) ::ₘ (↑c : Pos) = (x-b) ::ₘ (x ::ₘ (↑c : Pos)).erase x
      rw [erase_cons_head]
    · have := big a (mem_coe.mp hm)
      omega
    · have ha := big a (mem_coe.mp (mem_of_le m (by simp)))
      left
      refine ⟨play c a b,mem_children _ _ _ hle m,?_⟩
      rw [large_play x c a b ha]
      exact congrArg (fun q => x ::ₘ q) (play_eq c a b)
  · rintro (⟨q,hq,rfl⟩|⟨a,ha,rfl⟩)
    · obtain ⟨a,b,hab,hb,hle,eqn⟩ := (move_iff c hc ↑q).mpr ⟨q,hq,rfl⟩
      have ha := big a (mem_coe.mp (mem_of_le hab (by simp)))
      refine ⟨a,b,hab.trans (le_cons_self _ x),hb,hle,?_⟩
      rw [large_play x c a b ha]
      exact congrArg (fun z => x ::ₘ z) eqn
    · have h := big a ha
      refine ⟨x,a,(pick_cons x a x (↑c : Pos)).mpr (Or.inl ⟨rfl,mem_coe.mpr ha⟩),
        hc a ha,h.le,?_⟩
      rw [if_neg (Nat.ne_of_gt h)]
      change (x-a) ::ₘ (↑c : Pos) = (x-a) ::ₘ (x ::ₘ (↑c : Pos)).erase x
      rw [erase_cons_head]

#print axioms large_moves
#print axioms move_iff
#print axioms decreases
#print axioms child_pos

end BCert
