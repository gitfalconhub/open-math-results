import LocalClock
import FlowApplication

/-! A fully local choice of one time per site for the ordinary game. -/
namespace BCert.Row12.Powers
open BCert.Window BCert.Window.Runs BCert.Second BCert.Second.Trace
open BCert.Row12.Warm Travel Progression
open scoped Classical
variable {L : Set Pos} {k a n r : ℕ} {c : ℕ → ℕ}

noncomputable def clock (L : Set Pos) (k : ℕ) :=
  localClock (field L) (2*k) (Early.horizon k)

noncomputable def byClocks (L : Set Pos) (k a n : ℕ) (c : ℕ → ℕ) :=
  capacity (Travel.sample L k) c a n

theorem whole_read (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k)
    (lo : ∀ r, a≤r → r≤a+n → clock L k r ≤ c r)
    (hi : ∀ r, a≤r → r≤a+n → c r ≤ Early.horizon k) :
    Reads (Travel.sample L k) c (Early.horizon k) a n := by
  intro r left right
  have q := (clock_ok (r:=r) (secondLaws law) (dRule law)
    (i:=2*k) (by omega) (T:=Early.horizon k) (by unfold Early.horizon;omega)
    (by omega) (by omega)).2
  exact ⟨hi _ left right,fun t low up =>
    q t (le_trans (lo _ left right) low) up⟩

theorem heap_sample (L : Set Pos) (k : ℕ) :
    Ends.atHeap L k = Travel.sample L k (Early.horizon k) := by
  funext r
  exact propext (heap_is_band L k r)

theorem any_clock_bound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k)
    (lo : ∀ r, a≤r → r≤a+n → clock L k r ≤ c r)
    (hi : ∀ r, a≤r → r≤a+n → c r ≤ Early.horizon k) :
    Ends.edges (Ends.atHeap L k) a (a+n) +
      Runs.bit (Ends.atHeap L k a) + Runs.bit (Ends.atHeap L k (a+n)) ≤
    byClocks L k a n c := by
  rw [heap_sample,←sameCount]
  exact flexible (whole_read law hk ha fit lo hi)

theorem local_bound (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (fit : a+n<k) :
    Ends.edges (Ends.atHeap L k) a (a+n) +
      Runs.bit (Ends.atHeap L k a) + Runs.bit (Ends.atHeap L k (a+n)) ≤
    byClocks L k a n (clock L k) := by
  apply any_clock_bound law hk ha fit (fun _ _ _ => le_rfl)
  intro r _ _
  exact le_trans (latest_bounds _ _ _ _).2 (by unfold Early.horizon;omega)

theorem family_from_clocks (law : IsPSet L) (D M x : ℕ)
    (find : ∀ p, x < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        5 ≤ k ∧ ∃ a n c, 1 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧
          (∀ r, a≤r → r≤a+n → clock L k r ≤ c r) ∧
          (∀ r, a≤r → r≤a+n → c r ≤ Early.horizon k) ∧
          (3*M+1)*byClocks L k a n c < M*n) : Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none D M x
  obtain ⟨t,ht,hk,a,n,c,ha,fit,wide,lo,hi,low⟩ := find p g hp o m hm
  let k := p^(m*t+1)
  have above := any_clock_bound law hk ha fit lo hi
  have le : Ends.edges (Ends.atHeap L k) a (a+n) ≤ byClocks L k a n c :=
    le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) above)
  exact (not_lt.mpr (le_trans (bs t ht a n ha fit wide) (Nat.mul_le_mul_left _ le))) low

#print axioms whole_read
#print axioms heap_sample
#print axioms any_clock_bound
#print axioms local_bound
#print axioms family_from_clocks
end BCert.Row12.Powers
