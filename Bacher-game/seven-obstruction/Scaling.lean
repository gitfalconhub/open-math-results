import Mathlib.Data.Multiset.MapFold
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/- Scaling in Roland Bacher's game. The move and losing-set conventions
   follow Sudharsan Rajendiran's Left to Solve statement mo-401753. -/
namespace BacherScaling
open Multiset
abbrev Pos := Multiset ℕ

def outcome (s : Pos) (a b : ℕ) : Pos :=
  if a = b then s.erase a else (a-b) ::ₘ s.erase a

def Move (s t : Pos) : Prop :=
  ∃ a b : ℕ, a ::ₘ b ::ₘ 0 ≤ s ∧ 0 < b ∧ b ≤ a ∧ t = outcome s a b

def IsPSet (L : Set Pos) : Prop :=
  ∀ s, s ∈ L ↔ ∀ t, Move s t → t ∉ L

variable {k : ℕ} {s t : Pos}

private theorem mul_inj (hk : 0 < k) : Function.Injective (k * ·) :=
  fun _ _ h => Nat.mul_left_cancel hk h

private theorem scale_outcome (hk : 0 < k) (s : Pos) (a b : ℕ) :
    map (k * ·) (outcome s a b) = outcome (map (k * ·) s) (k*a) (k*b) := by
  unfold outcome
  simp only [show k*a = k*b ↔ a = b from (mul_inj hk).eq_iff]
  split <;> simp only [map_cons, Nat.mul_sub, Multiset.map_erase (k * ·) (mul_inj hk)]

theorem moves (hk : 0 < k) :
    Move (map (k * ·) s) t ↔ ∃ q, Move s q ∧ map (k * ·) q = t := by
  constructor
  · rintro ⟨x,y,hxy,hy,hle,rfl⟩
    obtain ⟨a,_,rfl⟩ := mem_map.mp (mem_of_le hxy (show x ∈ x ::ₘ y ::ₘ 0 by simp))
    obtain ⟨b,_,rfl⟩ := mem_map.mp (mem_of_le hxy (show y ∈ k*a ::ₘ y ::ₘ 0 by simp))
    have pair : a ::ₘ b ::ₘ 0 ≤ s := (map_le_map_iff (mul_inj hk)).mp (by simpa using hxy)
    have hb : 0 < b := by
      by_contra h
      have : b = 0 := by omega
      simp [this] at hy
    exact ⟨_, ⟨a,b,pair,hb,Nat.le_of_mul_le_mul_left hle hk,rfl⟩, scale_outcome hk s a b⟩
  · rintro ⟨q,⟨a,b,h,hb,hle,rfl⟩,rfl⟩
    exact ⟨k*a,k*b, by simpa using (map_le_map (f := (k * ·)) h),
      Nat.mul_pos hk hb, Nat.mul_le_mul_left _ hle, scale_outcome hk s a b⟩

private theorem decreases (h : Move s t) : t.sum < s.sum := by
  obtain ⟨a,b,hab,hb,hle,rfl⟩ := h
  have ha : a ∈ s := mem_of_le hab (by simp)
  have e := congrArg Multiset.sum (cons_erase ha)
  rw [sum_cons] at e
  unfold outcome
  split
  · omega
  · rw [sum_cons]; omega

theorem scale_iff (hk : 0 < k) {L : Set Pos} (hL : IsPSet L) (p : Pos) :
    map (k * ·) p ∈ L ↔ p ∈ L := by
  induction p using WellFounded.induction (measure (fun q : Pos => q.sum)).wf with
  | h p ih =>
    rw [hL, hL p]
    constructor
    · intro h q m
      exact fun hq => h _ ((moves hk).mpr ⟨q,m,rfl⟩) ((ih q (decreases m)).mpr hq)
    · intro h t m
      obtain ⟨q,mq,rfl⟩ := (moves hk).mp m
      exact fun hq => h _ mq ((ih q (decreases mq)).mp hq)

#print axioms moves
#print axioms scale_iff
end BacherScaling
