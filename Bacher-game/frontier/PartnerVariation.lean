import PartnerMarks

/-!
How often must a row change if no late partner exists?
Deleting entries cannot increase the number of changes. This gives
a sufficient condition involving only two separate variation counts.
-/
namespace BCert.Row12.UnitRows
open Progression
namespace Variation
variable {L : Set Pos} {k : ℕ}

def cost (a b : Bool) : ℕ := if a=b then 0 else 1

def walk (a : Bool) : List Bool → ℕ
  | [] => 0
  | b::bs => cost a b + walk b bs

/-- Choosing either starting value for free removes the first edge cost. -/
def changes (xs : List Bool) : ℕ := min (walk false xs) (walk true xs)

theorem first (x : Bool) (xs : List Bool) : changes (x::xs) = walk x xs := by
  cases x <;> simp [changes,walk,cost]

private theorem triangle (a b c : Bool) : cost a c ≤ cost a b + cost b c := by
  cases a <;> cases b <;> cases c <;> decide

private theorem prepend (a b : Bool) (bs : List Bool) : walk a bs ≤ walk a (b::bs) := by
  cases bs with
  | nil => simp [walk]
  | cons c cs =>
    have := triangle a b c
    simp only [walk]
    omega

private theorem walk_le {xs ys : List Bool} (h : xs.Sublist ys) :
    ∀ a, walk a xs ≤ walk a ys := by
  induction h with
  | slnil => exact fun _ => le_rfl
  | cons b _ ih => exact fun a => (ih a).trans (prepend a b _)
  | cons_cons b _ ih =>
    intro a
    simp only [walk]
    exact Nat.add_le_add_left (ih b) _

theorem erase_le {xs ys : List Bool} (h : xs.Sublist ys) :
    changes xs ≤ changes ys :=
  min_le_min (walk_le h false) (walk_le h true)

noncomputable def bit (P : Prop) : Bool := by classical exact decide P

private theorem bit_iff (P : Prop) : bit P=true ↔ P := by
  classical
  simp [bit]

def sites (k : ℕ) : List ℕ := List.range' 1 (k-1)

noncomputable def chosen (L : Set Pos) (k : ℕ) : List ℕ :=
  (sites k).filter fun r => bit (Marked L k r)

noncomputable def actual (L : Set Pos) (k : ℕ) : ℕ :=
  changes ((sites k).map fun r => bit (Probe L 1 k r))

noncomputable def required (L : Set Pos) (k : ℕ) : ℕ :=
  changes ((chosen L k).map fun r => bit (r%2=0))

/-- A lower bound on the variation forced by failure. -/
theorem obstruction (law : IsPSet L) (odd : k%2=1) (miss : ¬Partner k) :
    required L k ≤ actual L k := by
  have sub : (chosen L k).Sublist (sites k) := List.filter_sublist
  have matchBits : ((chosen L k).map fun r => bit (r%2=0)) =
      ((chosen L k).map fun r => bit (Probe L 1 k r)) := by
    apply List.map_congr_left
    intro r hr
    have mk : Marked L k r := (bit_iff _).mp (List.mem_filter.mp hr).2
    exact congrArg bit (propext (forced law odd miss mk).symm)
  unfold required actual
  rw [matchBits]
  exact erase_le (sub.map _)

theorem partner (law : IsPSet L) (odd : k%2=1)
    (gap : actual L k < required L k) : Partner k := by
  by_contra miss
  exact (Nat.not_le.mpr gap) (obstruction law odd miss)

theorem primes (law : IsPSet L) (b : ℕ) (hb : 2≤b)
    (h : ∀ p, b<p → p.Prime → actual L p < required L p) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, b<f i ∧ (f i).Prime) ∧
      ∀ i j, i<j → Good (members [4*f j,4*f i,2,1]) := by
  apply primeReduction b
  intro p lt prim
  have odd : p%2=1 := (Nat.odd_iff.mp (prim.odd_of_ne_two (by omega)))
  exact partner law odd (h p lt prim)

/-- One successful comparison in every reduced odd class, beyond
    each given cutoff, already suffices for an infinite family. -/
theorem classes (law : IsPSet L)
    (h : ∀ t : Course, ∃ k, t.has k ∧ actual L k < required L k) : Family := by
  by_contra none
  obtain ⟨t,_,miss⟩ := emptyCourse none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨k,hk,gap⟩ := h t
  exact miss k hk (partner law hk.2.1 gap)

#print axioms first
#print axioms erase_le
#print axioms obstruction
#print axioms partner
#print axioms primes
#print axioms classes
end Variation
end BCert.Row12.UnitRows
