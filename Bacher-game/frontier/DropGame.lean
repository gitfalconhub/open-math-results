import ClockGame
import FixedFalls

/-!
The earlier reading and the ordinary answers have identical bits
immediately to the right of every final one. In particular all
final 10 pairs occupy the same two sites in the earlier reading.
-/
namespace BCert.Row12.Powers
open BCert.Second BCert.Second.Trace BCert.Window BCert.Window.Directed
open BCert.Row12.Warm Travel Progression UnitRows
open scoped Classical
variable {L : Set Pos} {k a n r : ℕ} {c : ℕ → ℕ}

noncomputable def offset (L : Set Pos) (k : ℕ) :=
  twoClock (field L) (2*k) (Early.horizon k)

noncomputable def earlyWord (L : Set Pos) (k : ℕ) (c : ℕ → ℕ) :=
  snapshot (field L) (2*k) c

def allows (L : Set Pos) (k : ℕ) (c : ℕ → ℕ) (r : ℕ) :=
  offset L k r ≤ c r ∧ c r ≤ Early.horizon k

theorem own_offset (L : Set Pos) (k r : ℕ) : allows L k (offset L k) r :=
  ⟨le_rfl,(shift_bounds _ _ _ _ (by unfold Early.horizon;omega)).2⟩

theorem capture (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (fit : r<k)
    (ok : allows L k c r) (yes : Ends.atHeap L k r) :
    earlyWord L k c r := by
  rw [heap_sample] at yes
  exact visible (secondLaws law) (dRule law) (by omega) (by unfold Early.horizon;omega)
    hr (by omega) ok.1 ok.2 yes

theorem next_exact_bit (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (fit : r+1<k)
    (ok : allows L k c (r+1)) (yes : Ends.atHeap L k r) :
    Ends.atHeap L k (r+1) ↔ earlyWord L k c (r+1) := by
  rw [heap_sample] at yes ⊢
  exact exact_right (secondLaws law) (dRule law) (by omega) (by unfold Early.horizon;omega)
    hr (by omega) ok.1 ok.2 yes

theorem fixedDrop (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (fit : r+1<k)
    (one : allows L k c r) (two : allows L k c (r+1))
    (pair : dropAt (Ends.atHeap L k) r) :
    dropAt (earlyWord L k c) r :=
  ⟨capture law hk hr (by omega) one pair.1,
    fun h => pair.2 ((next_exact_bit law hk hr fit two pair.1).mpr h)⟩

theorem dropBound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k)
    (ok : ∀ r, a≤r → r≤a+n → allows L k c r) :
    Ends.edges (Ends.atHeap L k) a (a+n) + Runs.bit (Ends.atHeap L k a) ≤
      changes (earlyWord L k c) a n + Runs.bit (earlyWord L k c a) := by
  rw [←sameCount]
  apply Directed.variation
  · intro r lo hi
    exact fixedDrop law hk (by omega) (by omega)
      (ok _ lo (by omega)) (ok _ (by omega) hi)
  exact capture law hk (by omega) fit (ok _ (by omega) le_rfl)

theorem wholeDropBound (law : IsPSet L) (hk : 5≤k) :
    Ends.edges (Ends.atHeap L k) 1 (1+(k-2)) + Runs.bit (Ends.atHeap L k 1) ≤
      changes (earlyWord L k (offset L k)) 1 (k-2) +
        Runs.bit (earlyWord L k (offset L k) 1) :=
  dropBound law hk (by decide) (by omega) (fun _ _ _ => own_offset _ _ _)

theorem family_from_drops (law : IsPSet L) (D M x : ℕ)
    (find : ∀ p, x < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        5 ≤ k ∧ ∃ a n c, 1 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧
          (∀ r, a≤r → r≤a+n → allows L k c r) ∧
          (3*M+1)*(changes (earlyWord L k c) a n + Runs.bit (earlyWord L k c a)) < M*n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none D M x
  obtain ⟨t,ht,hk,a,n,c,ha,fit,wide,ok,low⟩ := find p g hp o m hm
  have above := dropBound law hk ha fit ok
  exact (not_lt.mpr (le_trans (bs t ht a n ha fit wide)
    (Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) above)))) low

#print axioms own_offset
#print axioms capture
#print axioms next_exact_bit
#print axioms fixedDrop
#print axioms dropBound
#print axioms wholeDropBound
#print axioms family_from_drops
end BCert.Row12.Powers
