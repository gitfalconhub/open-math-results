import PackingGame
import MaskDominance
import StripBudget

/-!
Retaining the shared input sites always does at least as well as
scanning the final word with the same width. More width is safe.
-/
namespace BCert.Row12.Powers
open BCert.Second BCert.Second.Trace BCert.Window
open BCert.Row12.Warm Travel Progression
open scoped Classical
variable {L : Set Pos} {k a n w v K : ℕ}

theorem score_dominates (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k) (w : ℕ) :
    scoreTest L k w a n (estimate (field L) (2*k) w (endTime k) a n) := by
  apply (scoreSharp law hk ha).mpr
  intro z h
  have input : sampledMask (field L) (2*k) w (times L k) z := by
    intro r _ _
    exact ⟨fun no yes => h.high r yes no,h.low r⟩
  have ht : 1≤Early.horizon k := by unfold Early.horizon;omega
  exact dominance (i:=2*k) (h:=n) (secondLaws law) (dRule law) (by omega) ht
    (front_ready (field L) (2*k) ht) input ha (by omega)

theorem score_wider (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (wide : w≤v)
    (yes : scoreTest L k w a n K) : scoreTest L k v a n K := by
  apply (scoreSharp law hk ha).mpr
  intro z h
  apply (scoreSharp law hk ha).mp yes
  have ref (r : ℕ) : Refines (inputMask L k w r) (inputMask L k v r) := increase wide
  exact ⟨fun r on => h.low r ((ref r).2 on),
    fun r on off => h.high r on ((ref r).1 off)⟩

#print axioms score_dominates
#print axioms score_wider
end BCert.Row12.Powers
