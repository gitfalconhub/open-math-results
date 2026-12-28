import Frequency
import Vertical
import StrideLedger

/-!
The estimates for actual four-heap P positions. The proof takes only
the ordinary outcome specification and the displayed size conditions.
-/
namespace BCert.Row12.Powers
open BCert.Window BCert.Second BCert.Row12.Warm Progression Finset
open scoped Classical

variable {L : Set Pos} {k a n D : ℕ} {u : ℕ → ℕ}

theorem dRule (law : IsPSet L) : DLaw (field L) :=
  fun hi hj => stepD law hi hj

def endTime (k : ℕ) := 2 * Early.horizon k

theorem actualCount (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (m : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+m) =
      changes (band (field L) (2*k) (endTime k)) a m := by
  have e : Ends.edges (Ends.atHeap L k) a (a+m) = Ends.edges (Probe L 1 k) a (a+m) := by
    unfold Ends.edges
    congr 1
    apply filter_congr
    intro r h
    obtain ⟨lo,_⟩ := mem_Ico.mp h
    rw [Ends.atHeap,Ends.atHeap,Early.fast_probe law hk (by omega),
      Early.fast_probe law hk (by omega)]
  exact e.trans (ordinary law hk ha m)

def Cuts (k a n : ℕ) (u : ℕ → ℕ) :=
  (∀ r, a ≤ r → r < a+n → 1 ≤ u r ∧ u r ≤ endTime k) ∧
    (∀ r, a ≤ r → r+1 < a+n → u r ≤ u (r+1))

noncomputable def upstream (L : Set Pos) (k a n : ℕ) (u : ℕ → ℕ) :=
  vertical (field L) (2*k) u (endTime k) a n

noncomputable def lostEdges (L : Set Pos) (k a n : ℕ) (u : ℕ → ℕ) :=
  Window.total (sky u (endTime k) (Flux.losses (band (field L) (2*k)))) a n

theorem upstreamBound (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n<k)
    (cut : Cuts k a n u) :
    Ends.edges (Ends.atHeap L k) a (a+n) + 2*lostEdges L k a n u ≤
      upstream L k a n u := by
  rw [actualCount law hk ha]
  exact verticalBound (secondLaws law) (dRule law) (by omega) ha (by omega) cut.1 cut.2

theorem busyUpstream (law : IsPSet L) (hk : 5 ≤ k) (busy : Busy L k D)
    (ha : 1 ≤ a) (fit : a+n<k) (wide : k ≤ n^D) (cut : Cuts k a n u) :
    n + 44*lostEdges L k a n u ≤ 22*upstream L k a n u := by
  have h := upstreamBound law hk ha fit cut
  have b := busy a n ha fit wide
  omega

theorem family_of_upstream (law : IsPSet L) (D b : ℕ)
    (few : ∀ p, b < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        5 ≤ k ∧ ∃ a n u, 1 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧ Cuts k a n u ∧
          22*upstream L k a n u < n + 44*lostEdges L k a n u) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := frequency law none D b
  obtain ⟨t,ht,hk,a,n,u,l,h,w,cut,v⟩ := few p g hp o m hm
  exact (not_lt.mpr (busyUpstream law hk (bs t ht) l h w cut)) v

theorem asStrides (p : Field) (i t a m : ℕ) :
    changes (band p i t) a m = strides (p.E i) (atX i t a) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold changes strides at *
    rw [Window.total,Window.total,ih,Nat.zero_add]
    unfold delta jump diff band atX
    rw [show i*t+2*(a+m)=i*t+2*a+2*m by omega,
      show i*t+2*(a+m+1)=i*t+2*a+2*m+2 by omega]

/-- A full lag-width strip includes all the specified edges.
There is one bit of boundary allowance for the entire strip. -/
theorem stripAtGame (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (hn : n ≤ k)
    {b N : ℕ} (hb : 4*k ≤ b)
    (loc : b-2*k+2*N=atX (2*k) (endTime k) a) :
    Ends.edges (Ends.atHeap L k) a (a+n) + saved (field L) (2*k) b N ≤
      strides (E L (2*k)) (b-2*k) k + cost (field L) (2*k) b N + 1 := by
  have u := stripBound (secondLaws law) (dRule law) (by omega : 2≤k) hb N
  rw [loc,← asStrides] at u
  rw [actualCount law hk ha]
  exact le_trans (Nat.add_le_add_right (Window.mono hn) _) u

theorem location (k a : ℕ) :
    4*k+2*a-2*k+2*(k*(endTime k-1)) = atX (2*k) (endTime k) a := by
  have e : 1 ≤ endTime k := by unfold endTime Early.horizon;omega
  have l := Nat.mul_le_mul_left k e
  unfold atX
  rw [Nat.mul_sub,Nat.mul_one,Nat.mul_assoc]
  omega

#print axioms dRule
#print axioms actualCount
#print axioms upstreamBound
#print axioms busyUpstream
#print axioms family_of_upstream
#print axioms stripAtGame
#print axioms location
end BCert.Row12.Powers
