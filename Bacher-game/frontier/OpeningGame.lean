import FastBudget
import OpeningCost

namespace BCert.Row12.Powers
open BCert.Advance.Fast BCert.Window BCert.Window.Runs
open BCert.Row12.Warm BCert.Row12.Travel Progression

variable {L : Set Pos} {k r a n : ℕ}

/-- First site after which every new rise needs the full triple.
    It is 2, 3 or 4 according to the residue class of k modulo three. -/
def cutoff (k : ℕ) := 2+k%3

def width (k : ℕ) := k-fastTime k

theorem back_zone (law : IsPSet L) (hk : 12≤k) : Back (Early.board L) (2*k) (fastTime k) := by
  refine ⟨zone law hk,?_,?_⟩
  · intro j hj
    apply Faster.even law (by omega) (by omega)
    rw [show 2*k-6-1=2*k-7 by omega]
    have h := Nat.mul_le_mul_left (2*k-7)
      (show Advance.Fast.count (2*k-7) ≤ fastTime k - 2 by unfold Advance.Fast.count fastTime;omega)
    have s := Nat.mul_le_mul_right (fastTime k-2) (show 1≤2*k-7 by omega)
    have l : 8≤fastTime k-2 := by unfold fastTime;omega
    rw [show 2*k-5=2*k-7+2 by omega,Nat.add_mul] at hj
    omega
  intro hit j hj
  apply Faster.odd law (by omega) (by omega)
  have ub := Nat.mul_le_mul_left (2*k-5)
    (show Advance.Fast.count (2*k-5) ≤ fastTime k - 2 by unfold Advance.Fast.count fastTime at *;omega)
  omega

theorem cutoff_range (k : ℕ) : 2 ≤ cutoff k ∧ cutoff k ≤ 4 ∧
    2*k+9 ≤ 2*cutoff k+3*fastTime k := by unfold cutoff fastTime;omega

theorem wider_agreement (law : IsPSet L) (hk : 12≤k) (fit : r<k)
    (lo : width k < r) : Ends.atHeap L k r ↔ Travel.sample L k (k/3) r := by
  rw [← fast_read law (by omega : 8≤k), ← old_read]
  exact (back_zone law hk).last (Early.laws law) (by omega)
    (by unfold width at lo;omega)

theorem fast_mono (law : IsPSet L) (hk : 12≤k) (hr : 1≤r) (fit : r<k)
    (on : Travel.sample L k (k/3) r) : Ends.atHeap L k r := by
  rw [← fast_read law (by omega : 8≤k)]
  rw [← old_read] at on
  exact ((zone law hk).update (Early.laws law) hr (by omega)).mpr (.inl on)

theorem new_rise (law : IsPSet L) (hk : 12≤k) (ha : cutoff k ≤ r) (fit : r+1<k)
    (off : ¬Ends.atHeap L k r) (on : Ends.atHeap L k (r+1)) :
    (¬Travel.sample L k (k/3) r ∧ Travel.sample L k (k/3) (r+1)) ∨
      opening (carried L k) (r+1) := by
  have ⟨lo,_,w⟩ := cutoff_range k
  rw [← fast_read law (by omega : 8≤k)] at off on
  rw [← old_read,←carry_read law hk]
  exact (back_zone law hk).rise (Early.laws law) (by omega) (by omega) (by omega) off on

theorem triple_window (law : IsPSet L) (hk : 12≤k) (ha : cutoff k≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) + bit (Travel.sample L k (k/3) a) +
        bit (Ends.atHeap L k (a+n)) ≤
      changes (Travel.sample L k (k/3)) a n + bit (Ends.atHeap L k a) +
        bit (Travel.sample L k (k/3) (a+n)) + 2*openings (carried L k) a n := by
  rw [←sameCount]
  exact opening_cost fun r lo hi => new_rise law hk (by omega) (by omega)

noncomputable def tripleCount (L : Set Pos) (k : ℕ) :=
  openings (carried L k) (cutoff k) (width k-cutoff k)

theorem triple_cap (L : Set Pos) (k : ℕ) :
    3*tripleCount L k ≤ width k-cutoff k+2 :=
  count_openings _ _ _

theorem triple_total (law : IsPSet L) (hk : 12≤k) :
    Ends.edges (Ends.atHeap L k) 1 (k-1) ≤
      changes (Travel.sample L k (k/3)) 1 (k-2) + 2*tripleCount L k + cutoff k := by
  have ⟨a,u,_⟩ := cutoff_range k
  have w : cutoff k ≤ width k ∧ width k ≤ k-1 := by unfold cutoff width fastTime;omega
  have none (x : ℕ) (hx : width k ≤ x) : ¬carried L k (x+1) := by
    intro h
    have := h.1
    unfold width fastTime at hx;omega
  rw [show k-1=1+(k-2) by omega,←sameCount]
  have p := whole_cost (n:=k-2) (a:=cutoff k) (by omega) (by omega)
    (v:=Ends.atHeap L k) (w:=Travel.sample L k (k/3)) (g:=carried L k)
    (fun r lo hi => new_rise law hk lo (by omega)) (fast_mono law hk (by omega) (by omega))
  rw [clip none w.1 (by omega)] at p
  exact p

#print axioms back_zone
#print axioms cutoff_range
#print axioms wider_agreement
#print axioms fast_mono
#print axioms new_rise
#print axioms triple_window
#print axioms triple_cap
#print axioms triple_total
end BCert.Row12.Powers
