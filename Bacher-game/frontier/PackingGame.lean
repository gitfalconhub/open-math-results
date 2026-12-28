import IntervalGame
import FourTests

/-!
Variation can be bounded using only the preceding row.
Unknown bits on the cut remain coupled through the interval formula.
-/
namespace BCert.Row12.Powers
open BCert.Second BCert.Second.Trace BCert.Window
open BCert.Row12.Warm Travel Progression
open scoped Classical
variable {L : Set Pos} {k a n r w K : ℕ}

noncomputable def inputMask (L : Set Pos) (k w r : ℕ) :=
  scan (field L) (2*k) w (slot k (times L k r) r)

def certain (L : Set Pos) (k w : ℕ) : Word := fun r => (inputMask L k w r).yes

def possible (L : Set Pos) (k w : ℕ) : Word := fun r => ¬(inputMask L k w r).no

def scoreTest (L : Set Pos) (k w a n K : ℕ) :=
  Packing.Four (firstSite L k) (certain L k w) (possible L k w) a n K

theorem fitsPrior (law : IsPSet L) (hk : 5≤k) (w : ℕ) :
    Packing.Limits (certain L k w) (possible L k w) (priorWord L k) := by
  have f (r : ℕ) : Fits (inputMask L k w r) (priorWord L k r) :=
    scan_sound (secondLaws law) (dRule law) (i:=2*k) (by omega) w _
  exact ⟨fun r => (f r).2,fun r on bad => (f r).1 bad on⟩

theorem scoreSharp (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) :
    scoreTest L k w a n K ↔
    ∀ z, Packing.Limits (certain L k w) (possible L k w) z →
      changes (Packing.reads (firstSite L k) z) a n ≤ K := by
  have h := fitsPrior law hk w
  exact Packing.four_exact (fun i q => h.high i (h.low i q))
    (fun _ lo _ => firstSite_mono L k (by omega) (Nat.le_succ _))
    (fun _ lo _ => (firstSite_bounds L k (by omega)).2)

theorem scoreUpper (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k)
    (yes : scoreTest L k w a n K) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ K := by
  have h := (scoreSharp law hk ha).mp yes _ (fitsPrior law hk w)
  have eq : changes (Ends.atHeap L k) a n =
      changes (Packing.reads (firstSite L k) (priorWord L k)) a n :=
    Packing.same_changes fun r lo hi => recover law hk (by omega) (by omega)
  rwa [←sameCount,eq]

theorem family_from_packing (law : IsPSet L) (D M x : ℕ)
    (find : ∀ p, x < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        5≤k ∧ ∃ a n w K, 1≤a ∧ a+n<k ∧ k≤n^D ∧ scoreTest L k w a n K ∧
          (3*M+1)*K < M*n) : Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none D M x
  obtain ⟨t,ht,hk,a,n,w,K,ha,fit,wide,yes,low⟩ := find p g hp o m hm
  exact (not_lt.mpr (le_trans (bs t ht a n ha fit wide)
    (Nat.mul_le_mul_left _ (scoreUpper law hk ha fit yes)))) low

#print axioms fitsPrior
#print axioms scoreSharp
#print axioms scoreUpper
#print axioms family_from_packing
end BCert.Row12.Powers
