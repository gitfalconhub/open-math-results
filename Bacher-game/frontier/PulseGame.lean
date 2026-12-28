import RareGame
import PulseBudget
import BlockCharge

namespace BCert.Row12.Powers
open BCert.Box BCert.Second BCert.Second.Trace BCert.Window
open BCert.Row12.Warm
open scoped Classical

variable {L : Set Pos} {k a n h t N : ℕ}

def starts (L : Set Pos) (k : ℕ) (c : ℕ → ℕ) :=
  Trace.seed (field L) (2*k) (endTime k) c

def struck (L : Set Pos) (k : ℕ) (c : ℕ → ℕ) :=
  hit (field L) (2*k) (endTime k) c

theorem edgeCharge (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k)
    (c : ℕ → ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+n) + total (still (starts L k c)) a n ≤
      n + total (touched (struck L k c)) a n := by
  rw [actualCount law hk ha]
  exact Trace.budget (i:=2*k) (T:=endTime k) (secondLaws law) (by omega) ha (by omega) (by unfold endTime;omega) c

theorem startCharge (law : IsPSet L) (hk : 5≤k) (_ha : 1≤a) (fit : a+2*n≤k)
    (c : ℕ → ℕ) (h : ℕ) :
    (rowBlocks (starts L k c) a n h).card ≤
      oddStrings L k h a n + h*(selected (struck L k c) a n 1).card := by
  apply blockCharge
  intro r lo up _ s
  by_cases bad : struck L k c r
  · exact .inr bad
  exact .inl (actualOne law hk (by omega) (by omega)
    (safe_seed (secondLaws law) (by omega) (by omega) s bad))

theorem checkedGrowth (law : IsPSet L) (hk : 5≤k) (_ha : 1≤a) (fit : a+2*n≤k) (h : ℕ) :
    (rowBlocks (confirmed (field L) (2*k) (endTime k)) a n h).card ≤ oddStrings L k h a n := by
  apply Finset.card_le_card
  intro x y
  obtain ⟨range,odd,left,bits⟩ := Finset.mem_filter.mp y
  have b := (Finset.mem_Ico.mp range).1
  apply Finset.mem_filter.mpr
  refine ⟨range,odd,left,?_⟩
  intro u hu
  exact actualOne law hk (by omega) (by omega)
    (confirmed_last (secondLaws law) (dRule law) (by omega) (bits u hu))

theorem noChange (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k)
    (ht : 4≤t) (ev : t%2=0) (arrival : endTime k=t+2*N)
    (start : ∀ r, a ≤ r → r ≤ a+n+N → lit (field L) (2*k) t r)
    (anchor : ∀ j, 1≤j → j≤N → lit (field L) (2*k) (t+2*j) a)
    (safe : ∀ j, 1≤j → j≤N → ∀ r, a<r → r≤a+n+N-j →
      calm (field L) (2*k) (t+2*j) r)
    (pulse : ∀ r, a ≤ r → r ≤ a+n → spike (field L) (2*k) (t-1) r) :
    Ends.edges (Ends.atHeap L k) a (a+n) = 0 := by
  rw [actualCount law hk ha,arrival]
  exact slab_flat (secondLaws law) (by omega) ha (by omega) ht ev start anchor safe pulse

#print axioms edgeCharge
#print axioms startCharge
#print axioms checkedGrowth
#print axioms noChange
end BCert.Row12.Powers
