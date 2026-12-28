import WordMoves
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
An explicit finite set of cores for Bacher's game. Each coordinate is an
upper bound on one original pile. Zero means absent. A designated unit
can always be retained during internal moves.
-/
namespace BCert.CoreBox
open Multiset

/-- Empty slots contribute no entry. -/
def put (j : ℕ) (s : Pos) : Pos := if j=0 then s else j ::ₘ s

def box : List ℕ → Finset Pos
  | [] => {0}
  | a::b => ((Finset.range (a+1)) ×ˢ box b).image (fun p => put p.1 p.2)

theorem size (b : List ℕ) : (box b).card ≤ (b.map Nat.succ).prod := by
  induction b with
  | nil => simp [box]
  | cons a b ih =>
    rw [box,List.map_cons,List.prod_cons]
    apply le_trans Finset.card_image_le
    rw [Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul_left (a+1) ih

theorem slot {a : ℕ} {b : List ℕ} {s : Pos} :
    s ∈ box (a::b) ↔ ∃ j ≤ a, ∃ t ∈ box b, put j t=s := by
  simp [box, Nat.lt_succ_iff, and_assoc, exists_and_left]

theorem original (b : List ℕ) (pos : ∀ a ∈ b, 0 < a) : (↑b : Pos) ∈ box b := by
  induction b with
  | nil => simp [box]
  | cons a b ih =>
    refine slot.mpr ⟨a,le_rfl,_,ih (fun j m => pos j (by simp [m])),?_⟩
    have h := pos a (by simp)
    rw [put,if_neg h.ne']
    rfl

theorem bounds {b : List ℕ} {s : Pos} {M : ℕ} (bound : ∀ a ∈ b, a ≤ M)
    (hs : s ∈ box b) : ∀ j ∈ s, 0 < j ∧ j ≤ M := by
  induction b generalizing s with
  | nil => simp [box] at hs; simp [hs]
  | cons a b ih =>
    obtain ⟨k,hk,t,ht,rfl⟩ := slot.mp hs
    have h := ih (fun j m => bound j (by simp [m])) ht
    have top := bound a (by simp)
    rw [put]
    split
    · exact h
    intro j m
    rcases mem_cons.mp m with rfl | mt
    · omega
    exact h j mt

private theorem commute (i j : ℕ) (s : Pos) :
    put i (j ::ₘ s) = j ::ₘ put i s := by
  unfold put
  split
  · rfl
  exact cons_swap _ _ _

/-- The box is closed even under arbitrary decreases of a selected pile. -/
theorem shrink {b : List ℕ} {s : Pos} {x i : ℕ} (hs : s ∈ box b)
    (m : x ∈ s) (le : i ≤ x) : put i (s.erase x) ∈ box b := by
  induction b generalizing s with
  | nil => simp [box] at hs; simp [hs] at m
  | cons a b ih =>
    obtain ⟨k,hk,t,ht,rfl⟩ := slot.mp hs
    unfold put at m ⊢
    by_cases zero : k=0
    · rw [if_pos zero] at m ⊢
      exact slot.mpr ⟨0,by omega,_,ih ht m,by rfl⟩
    rw [if_neg zero] at m ⊢
    by_cases same : x=k
    · subst k
      rw [erase_cons_head]
      exact slot.mpr ⟨i,by omega,t,ht,rfl⟩
    have mem : x ∈ t := (mem_cons.mp m).resolve_left same
    rw [erase_cons_tail _ (Ne.symm same)]
    refine slot.mpr ⟨k,hk,_,ih ht mem,?_⟩
    rw [put,if_neg zero]
    exact (commute i k (t.erase x)).symm

def anchored (b : List ℕ) : Finset Pos := (box b).image (fun s => 1 ::ₘ s)

theorem anchored_size (b : List ℕ) : (anchored b).card ≤ (b.map Nat.succ).prod :=
  le_trans Finset.card_image_le (size b)

theorem anchored_bounds {b : List ℕ} {s : Pos} {M : ℕ} (pm : 0 < M)
    (bound : ∀ a ∈ b, a ≤ M) (hs : s ∈ anchored b) :
    ∀ j ∈ s, 0 < j ∧ j ≤ M := by
  obtain ⟨q,mem,rfl⟩ := Finset.mem_image.mp hs
  intro j h
  rcases mem_cons.mp h with rfl|m
  · omega
  exact bounds bound mem _ m

theorem anchored_closed {b : List ℕ} {s t : Pos} (hs : s ∈ anchored b)
    (h : Move s t) : t ∈ anchored b := by
  obtain ⟨q,mem,rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨a,c,sel,pc,ca,rfl⟩ := h
  change a ::ₘ c ::ₘ 0 ≤ 1 ::ₘ q at sel
  by_cases one : a=1
  · subst a
    have eq : c=1 := by omega
    subst c
    have m : 1 ∈ q := by simpa using sel
    refine Finset.mem_image.mpr ⟨_,shrink mem m (by decide : 0 ≤ 1),?_⟩
    simp [put, cons_erase m]
  have m : a ∈ q := (mem_cons.mp (mem_of_le sel (by simp : a ∈ a ::ₘ c ::ₘ 0))).resolve_left one
  refine Finset.mem_image.mpr ⟨_,shrink mem m (show a-c ≤ a by omega),?_⟩
  change 1 ::ₘ put (a-c) (q.erase a) =
    if a=c then (1 ::ₘ q).erase a else (a-c) ::ₘ (1 ::ₘ q).erase a
  rw [erase_cons_tail _ (Ne.symm one),← commute,put]
  split <;> split <;> first | rfl | omega

#print axioms anchored_closed
end BCert.CoreBox
