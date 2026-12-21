import UniformMemory
import Scaling

namespace BCert.Uniform
open Multiset

variable {L : Set Pos} {B d n r : ℕ} {s : List ℕ}

def Narrow (B : ℕ) (s : List ℕ) := ∀ a ∈ s, 0<a ∧ a≤B
def times (d : ℕ) (s : List ℕ) := s.map (d*·)
def bit (L : Set Pos) (s : List ℕ) (d r n : ℕ) :=
  (↑((d*n+r)::times d s) : Pos) ∈ L

theorem lower {q : List ℕ} (h : Narrow B s) (hq : q ∈ children s) :
    Narrow B q ∧ (↑q : Pos).sum < (↑s : Pos).sum := by
  have hs := fun a m => (h a m).1
  have move := (move_iff s hs (↑q)).mpr ⟨q,hq,rfl⟩
  refine ⟨?_,decreases move⟩
  intro x hx
  refine ⟨child_pos hs hq x hx,?_⟩
  have small (a : ℕ) (ha : a ∈ (↑s : Pos)) := (h a (mem_coe.mp ha)).2
  obtain ⟨a,b,ab,_,_,E⟩ := move
  have ha := small a (mem_of_le ab (by simp))
  have H : x ∈ (↑q : Pos) := mem_coe.mpr hx
  rw [E] at H
  split at H
  · exact small x (mem_of_mem_erase H)
  · rcases mem_cons.mp H with rfl|m
    · omega
    exact small x (mem_of_mem_erase m)

theorem times_pos (h : Narrow B s) (hd : 0<d) :
    ∀ a ∈ times d s, 0<a := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Nat.mul_pos hd (h b hb).1

theorem internal (h : Narrow B s) (hd : 0<d) (t : Pos) :
    (∃ q ∈ children (times d s), (↑q : Pos) = t) ↔
      ∃ q ∈ children s, (↑(times d q) : Pos) = t := by
  rw [←move_iff _ (times_pos h hd)]
  change BacherScaling.Move (Multiset.map (d*·) (↑s : Pos)) t ↔ _
  rw [BacherScaling.moves hd]
  have solved (v : Pos) : BacherScaling.Move (↑s) v ↔
      ∃ q ∈ children s, (↑q : Pos) = v := move_iff _ (fun a m => (h a m).1) v
  constructor
  · rintro ⟨v,m,rfl⟩
    obtain ⟨q,hq,rfl⟩ := (solved v).mp m
    exact ⟨q,hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨↑q,(solved _).mpr ⟨q,hq,rfl⟩,rfl⟩

theorem equation (law : IsPSet L) (h : Narrow B s) (hd : 0<d) (r : ℕ) (hn : B<n) :
    bit L s d r n ↔ (∀ q ∈ children s, ¬ bit L q d r n) ∧
      (∀ a ∈ s, ¬ bit L s d r (n-a)) := by
  let x := d*n+r
  have big (a : ℕ) (ha : a ∈ times d s) : a<x := by
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt (h b hb).2 hn) hd)
      (Nat.le_add_right _ _)
  have px : 0<x := Nat.add_pos_left (Nat.mul_pos hd (by omega)) _
  have sub (a : ℕ) (ha : a ∈ s) : x-d*a=d*(n-a)+r := by
    have le := Nat.mul_le_mul_left d (le_trans (h a ha).2 hn.le)
    exact (Nat.sub_add_comm le).trans (congrArg (·+r) (Nat.mul_sub _ _ _).symm)
  have eq := large_moves x (times d s) (times_pos h hd) big px
  change (↑(x::times d s) : Pos) ∈ L ↔ _
  rw [law]
  constructor
  · intro v
    constructor
    · intro q hq
      obtain ⟨u,hu,E⟩ := (internal h hd (↑(times d q))).mpr ⟨q,hq,rfl⟩
      exact v _ ((eq _).mpr (Or.inl ⟨u,hu,congrArg (fun a => x ::ₘ a) E⟩))
    · intro a ha
      have H := v _ ((eq _).mpr (Or.inr ⟨d*a,List.mem_map.mpr ⟨a,ha,rfl⟩,rfl⟩))
      rw [sub a ha] at H
      exact H
  · rintro ⟨u,v⟩ y m
    rcases (eq _).mp m with ⟨q,hq,rfl⟩|⟨a,ha,rfl⟩
    · obtain ⟨t,ht,E⟩ := (internal h hd (↑q)).mp ⟨q,hq,rfl⟩
      change x ::ₘ (↑q : Pos) ∉ L
      rw [←E]
      exact u t ht
    · obtain ⟨a,ha0,rfl⟩ := List.mem_map.mp ha
      rw [sub a ha0]
      exact v a ha0

#print axioms equation
end BCert.Uniform
