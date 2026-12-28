import QuarterGame
import ClockLocal

/-!
The game test on an arbitrary vertical slice, with no earlier
observation of the current row. The cutoff b need not be common
to different windows, or to different prime powers.
-/
namespace BCert.Row12.Powers
open BCert.Row12.Warm Progression
open BCert.Second.Filter
variable {L : Set Pos} {k a n b D M : ℕ}

noncomputable def suffixCost (L : Set Pos) (k b a n : ℕ) :=
  budget (field L) (2*k) b (endTime k) a n

theorem suffixBound (law : IsPSet L) (hk : 5 ≤ k) (hb : 1 ≤ b)
    (ha : 1 ≤ a) (n : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ suffixCost L k b a n := by
  rw [actualCount law hk ha]
  exact clipped_bound (secondLaws law) (by omega) hb _ _ _

theorem suffixRequired (law : IsPSet L) (hk : 5 ≤ k) (forced : Frequent L k D M)
    (hb : 1 ≤ b) (ha : 1 ≤ a) (fit : a+n < k) (wide : k ≤ n^D) :
    M*n ≤ (4*M+1)*suffixCost L k b a n :=
  le_trans (forced a n ha fit wide)
    (Nat.mul_le_mul_left _ (suffixBound law hk hb ha n))

/-- Finding one successful suffix on a suitable power suffices. -/
theorem family_of_suffix (law : IsPSet L) (D M c : ℕ)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        5 ≤ k ∧ ∃ a n b, 1 ≤ b ∧ 1 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧
          (4*M+1)*suffixCost L k b a n < M*n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearQuarter law none D M c
  obtain ⟨t,ht,hk,a,n,b,hb,l,h,w,v⟩ := low p g hp o m hm
  exact (not_lt.mpr (suffixRequired law hk (bs t ht) hb l h w)) v

/-- One whole augmented row is unnecessary. In this concrete test
the interval is the ordinary word with its k-2 internal edges. -/
theorem family_whole (law : IsPSet L) (c : ℕ)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        5 ≤ k ∧ ∃ b, 1 ≤ b ∧ 25*suffixCost L k b 1 (k-2) < 6*(k-2)) :
    Family := by
  apply family_of_suffix law 2 6 c
  intro p gt hp h m pos
  obtain ⟨t,ht,hk,b,hb,ok⟩ := low p gt hp h m pos
  let j := p^(m*t+1)
  have h1 : j ≤ (j-2)^2 := by
    rw [sq]
    have g : 2*(j-2) ≤ (j-2)*(j-2) := Nat.mul_le_mul_right _ (by unfold j;omega)
    unfold j at *
    omega
  exact ⟨t,ht,hk,1,j-2,b,hb,by decide,by unfold j;omega,h1,ok⟩

#print axioms suffixBound
#print axioms suffixRequired
#print axioms family_of_suffix
#print axioms family_whole
end BCert.Row12.Powers
