import PathTable
import DropCapSign

/-! The initial time and the choice of estimate may vary over
subintervals. Taking t=0 throughout uses only row 2k−1. -/
namespace BCert.Row12.Cuts
open Travel BCert.Row12.Warm Early Crossing Falling Progression
open BCert.Second.Gap (unit rise odd north ups)
open BCert.Paths (Meter Board safe table)
open BCert.Window (Word changes)
variable {L : Set Pos} {k j r a n t limit : ℕ}
noncomputable section

def signedCost (L : Set Pos) (k a n : ℕ) :=
  let u := rising L k (horizon k)
  let d := (caps L k (horizon k)).drop
  Parity.offers u d a n - Parity.conflicts u d a n

def best (L : Set Pos) (k t a n : ℕ) :=
  min (min (plain L k t a n) (signedCost L k a n))
    (min (scoreBound (caps L k (horizon k)) (rising L k (horizon k)) a n)
      (min (viaRise L k t a n) (viaDrop L k t a n)))

theorem physical_best (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    (t : ℕ) : Ends.edges (Ends.atHeap L k) a (a+n) ≤ best L k t a n := by
  refine le_min (le_min (plain_cost law hk ha fit t) ?_) (le_min
    (score_physical law hk ha fit) (le_min (rise_cost law hk ha fit t)
      (drop_cost law hk ha fit t)))
  have h := Parity.sign_physical law hk ha fit
  simp only [signedCost] at *
  omega

inductive Cover (L : Set Pos) (k : ℕ) : ℕ → ℕ → ℕ → Prop where
  | block (a n t : ℕ) : Cover L k a n (best L k t a n)
  | join {a n m c d : ℕ} : Cover L k a n c → Cover L k (a+n) m d →
      Cover L k a (n+m) (c+d)

theorem from_cover (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    {cost : ℕ} (h : Cover L k a n cost) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ cost := by
  induction h with
  | block a n t => exact physical_best law hk ha fit t
  | @join a n m c d _ _ first last =>
    have x := first ha (by omega)
    have y := last (by omega) (by omega)
    rw [Powers.actualCount law hk ha] at x ⊢
    rw [Powers.actualCount law hk (by omega : 1 ≤ a+n)] at y
    let w := Travel.sample L k (horizon k)
    change changes w a (n+m) ≤ _
    change changes w a n ≤ _ at x
    change changes w (a+n) m ≤ _ at y
    unfold changes at *
    rw [BCert.Window.splitCost (by omega : n ≤ n+m),Nat.add_sub_cancel_left]
    exact Nat.add_le_add x y

theorem family_by_cover (law : IsPSet L) (c D M : ℕ)
    (small : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ u, 0 < u ∧ let k := p^(m*u+1);
        5 ≤ k ∧ ∃ a n b, 1 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧ Cover L k a n b ∧
          (3*M+1)*b < M*n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := Powers.nearThird law none D M c
  obtain ⟨u,hu,hk,a,n,b,ha,fit,wide,cv,win⟩ := small p g hp o m hm
  have x := bs u hu a n ha fit wide
  have y := Nat.mul_le_mul_left (3*M+1) (from_cover law hk ha fit cv)
  exact (not_lt.mpr (le_trans x y)) win

#print axioms physical_best
#print axioms from_cover
#print axioms family_by_cover

end
end BCert.Row12.Cuts
