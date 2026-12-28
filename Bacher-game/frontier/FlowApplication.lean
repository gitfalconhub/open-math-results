import RunPeak
import Oscillation
import NotchIndex
import DiagonalHold

namespace BCert.Row12.Powers
open BCert.Second BCert.Second.Trace BCert.Window
open BCert.Row12.Warm Travel Progression
open scoped Classical
variable {L : Set Pos} {k s t r a n : ℕ}

theorem heap_is_band (L : Set Pos) (k r : ℕ) :
    Ends.atHeap L k r ↔ band (field L) (2*k) (endTime k) r := by
  change Ends.atHeap L k r ↔ E L (2*k) (atX (2*k) (endTime k) r)
  unfold E
  rw [show 2*(2*k)=4*k by ring,show 2*atX (2*k) (endTime k) r=4*(2*k*Early.horizon k+r)
    by unfold atX endTime;ring]
  rfl

def upstreamSix (L : Set Pos) (k x : ℕ) :=
  E L (2*k-1) (x+2*k-2) ∨ E L (2*k-1) (x+2*k-6) ∨
  D L (2*k-2) (x-1) ∨ D L (2*k-2) (x-3) ∨
  E L (2*k-2) (x-3) ∨ E L (2*k-1) (x-2*k-2)

def available (L : Set Pos) (k n r : ℕ) :=
  (¬Travel.sample L k n (r+3) ∧ Travel.sample L k n (r+4)) ∨
    upstreamSix L k (mid k n (r+4))

theorem five_before (law : IsPSet L) (hk : 5 ≤ k) (hr : 1 ≤ r) (fit : r+4 < k)
    (hn : 1 ≤ n) (h : band (field L) (2*k) (2*n+2) r ∧
      ¬band (field L) (2*k) (2*n+2) (r+1) ∧ band (field L) (2*k) (2*n+2) (r+2) ∧
      ¬band (field L) (2*k) (2*n+2) (r+3) ∧ band (field L) (2*k) (2*n+2) (r+4)) :
    available L k n r := by
  have inside := indexed (i:=2*k) (r:=r+4) (t:=2*n) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have f := (five_shape hr (by omega : 6 ≤ 2*k)).mpr h
  by_cases pair : inheritPair (field L) (2*k) (atX (2*k) (2*n+1) (r+4))
  · left
    unfold inheritPair at pair
    rw [Trace.jump,Nat.add_sub_cancel,show atX (2*k) (2*n) (r+4)-2=atX (2*k) (2*n) (r+3)
      by unfold atX;omega] at pair
    exact pair
  exact .inr (six_causes (secondLaws law) (dRule law) inside f pair)

theorem finalFive (law : IsPSet L) (hk : 5 ≤ k) (hr : 1 ≤ r) (par : r%2=0)
    (fit : r+4 < k) (h : orderedAt (Ends.atHeap L k) 5 r) :
    available L k (Early.horizon k-1) r := by
  apply five_before law hk hr fit (by unfold Early.horizon;omega)
  have eq : 2*(Early.horizon k-1)+2=endTime k := by unfold endTime Early.horizon;omega
  rw [eq]
  simp only [←heap_is_band]
  exact ⟨(h 0 (by decide)).mpr (by omega),fun u => (by omega : ¬(r+1)%2=0)
    ((h 1 (by decide)).mp u),(h 2 (by decide)).mpr (by omega),fun u =>
    (by omega : ¬(r+3)%2=0) ((h 3 (by decide)).mp u),(h 4 (by decide)).mpr (by omega)⟩

open Finset

noncomputable def candidates (L : Set Pos) (k a n : ℕ) :=
  ((Ico a (a+2*n)).filter fun r =>
    r%2=0 ∧ r+5 ≤ a+2*n ∧ available L k (Early.horizon k-1) r).card

theorem fiveCount (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+2*n ≤ k) :
    orderedCount (Ends.atHeap L k) 5 0 a n ≤ candidates L k a n := by
  apply card_le_card
  intro r b
  obtain ⟨m,even,ends,pattern⟩ := mem_filter.mp b
  have u := (mem_Ico.mp m).1
  exact mem_filter.mpr ⟨m,even,ends,finalFive law hk (by omega) even (by omega) pattern⟩

theorem diagonalValue (law : IsPSet L) (hk : 5 ≤ k) (hr : 1 ≤ r)
    (hs : 1 ≤ s) (right : r+s=k) (time : s < Early.horizon k)
    (first : entry (field L) (2*k) (mid k s r))
    (route : lane (field L) (2*k) r (2*s+1) (endTime k)) :
    Ends.atHeap L k r ↔ Travel.sample L k s r := by
  have q := diagonal_gates hk hr hs right
  have big : 3*(2*k)+2 ≤ atX (2*k) (2*s+1) r := by
    have m := Nat.mul_le_mul_left (2*k) (show 3 ≤ 2*s+1 by omega)
    unfold atX
    omega
  have beginAt : lit (field L) (2*k) (2*s+1) r :=
    spark (secondLaws law) (by omega) big q.1 q.2 first
      (route _ le_rfl (by unfold endTime;omega)).1
  rw [heap_is_band]
  exact lane_equal (secondLaws law) (dRule law) (by omega) hr (by omega) hs beginAt route
    (Early.horizon k) (by omega) le_rfl

#print axioms heap_is_band
#print axioms five_before
#print axioms finalFive
#print axioms fiveCount
#print axioms diagonalValue
end BCert.Row12.Powers
