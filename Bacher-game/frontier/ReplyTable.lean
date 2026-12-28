import Strategy
import Std.Data.HashSet.Lemmas

/-!
A finite certifier for Bacher positions. Only the answers to legal moves
matter. The verifier does not rely on the method used to fill the set.
-/
namespace BCert.Chain.Replies
open Strategy

abbrev Table := Std.HashSet (List ℕ)

/-- Every member is positive and every option can return to a member. -/
def closedTable (b : Table) : Bool :=
  b.toList.all fun s => (s.all fun x => decide (0<x)) &&
    (children s).all fun q => (children q).any fun t => b.contains (canonical t)

theorem correct {b : Table} (valid : closedTable b = true)
    {s : List ℕ} (hs : s ∈ b) : Loses s := by
  intro L law
  have info := List.all_eq_true.mp valid s (Std.HashSet.mem_toList.mpr hs)
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.any_eq_true,
    Std.HashSet.contains_iff_mem] at info
  apply (law _).mpr
  intro p m bad
  obtain ⟨q,hq,rfl⟩ := (move_iff s info.1 _).mp m
  obtain ⟨w,hw,hm⟩ := info.2 _ hq
  have mv : Move (↑q) (↑w) := (move_iff q (child_pos info.1 hq) _).mpr ⟨w,hw,rfl⟩
  have safe := correct valid hm L law
  rw [canonical_ok] at safe
  exact (law _).mp bad _ mv safe
termination_by (↑s : Pos).sum
decreasing_by
  rw [canonical_ok]
  exact lt_trans (decreases mv) (decreases m)

/-- Check every nonempty subset separately. -/
def allPass (b : Table) (s : List ℕ) : Bool :=
  s.sublists.all fun t => t.isEmpty || b.contains (canonical t)

theorem all_correct {b : Table} (valid : closedTable b = true)
    {s : List ℕ} (nd : s.Nodup) (pass : allPass b s = true) : Good (members s) := by
  apply assemble nd
  intro t ht ne
  have ok := List.all_eq_true.mp pass t ht
  cases t with
  | nil => contradiction
  | cons u us =>
    apply correct valid
    simpa only [List.isEmpty_cons,Bool.false_or,Std.HashSet.contains_iff_mem] using ok

#print axioms correct
#print axioms all_correct
end BCert.Chain.Replies
