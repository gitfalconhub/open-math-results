import RunGame
import StairFree

/-!
The least cut clearing all odd-pair alerts on the ordinary word.
Only earlier odd-pair entries choose the cut. The sampled word on
that cut still uses the target row.
-/
namespace BCert.Row12.Powers
open BCert.Window BCert.Window.Runs
open BCert.Row12.Warm Travel Progression
open scoped Classical
variable {L : Set Pos} {k a b n r : ℕ} {c : ℕ → ℕ}

def flagged (L : Set Pos) (k n r : ℕ) := 1 ≤ n ∧ 1 ≤ r ∧ alarm L k n r

noncomputable def profile (L : Set Pos) (k : ℕ) :=
  cover (flagged L k) k (Early.horizon k)

theorem profile_ok (L : Set Pos) (k : ℕ) :
    Steps (profile L k) (Early.horizon k) ∧
    Admits (flagged L k) k (Early.horizon k) (profile L k) :=
  ⟨cover_steps _ _ (by unfold Early.horizon;omega),cover_admits _ _ _⟩

theorem earliest (slope : Steps c (Early.horizon k))
    (free : Admits (flagged L k) k (Early.horizon k) c) (r : ℕ) :
    profile L k r ≤ c r := cover_le slope free r

theorem no_late (law : IsPSet L) (hk : 8 ≤ k) (ha : 1 ≤ a)
    (left : a+Early.horizon k ≤ k) (fit : a+b < k)
    (slope : Steps c (Early.horizon k)) (enough : ∀ r, a ≤ r → r ≤ a+b → profile L k r ≤ c r) :
    total (charged (Travel.sample L k) c a b) 0 (Early.horizon k) = 0 := by
  have safe (s r : ℕ) (lo : a ≤ r) (up : r ≤ a+b) (sc : c r ≤ s) (le : s < Early.horizon k) :
      ¬alarm L k s r := by
    intro u
    have pos := (slope r).1
    have late := (profile_ok L k).2 s r le (by omega) ⟨by omega,by omega,u⟩
    have small := enough r lo up
    omega
  apply clipped
  · intro s sc le
    have off := safe s a (by omega) (by omega) sc le
    have h := (slope a).1
    rw [alarm,if_pos (by omega : a+s < k)] at off
    exact carryOne law (by omega) ha (by omega) off
  intro s r lo up sc le e
  have h := (slope r).1
  exact safe s r (by omega) up sc le
    (located law hk (by omega) (by omega) (by omega) le e)

theorem after_profile (law : IsPSet L) (hk : 8 ≤ k) (ha : 1 ≤ a)
    (left : a+Early.horizon k ≤ k) (fit : a+b < k)
    (slope : Steps c (Early.horizon k)) (enough : ∀ r, a ≤ r → r ≤ a+b → profile L k r ≤ c r) :
    Ends.edges (Ends.atHeap L k) a (a+b) +
        Runs.bit (Ends.atHeap L k a) + Runs.bit (Ends.atHeap L k (a+b)) ≤
      2*runCount (diag (Travel.sample L k) c) a b := by
  have h := stairBound law (by omega : 5 ≤ k) ha slope b
  rwa [no_late law hk ha left fit slope enough,Nat.mul_zero,Nat.add_zero] at h

noncomputable def runBound (L : Set Pos) (k a b : ℕ) :=
  2*runCount (diag (Travel.sample L k) (profile L k)) a b

theorem whole_profile (law : IsPSet L) (hk : 8 ≤ k) :
    Ends.edges (Ends.atHeap L k) 1 (1+(k-2)) +
      Runs.bit (Ends.atHeap L k 1) + Runs.bit (Ends.atHeap L k (1+(k-2))) ≤
      runBound L k 1 (k-2) :=
  after_profile law hk (by decide) (by unfold Early.horizon;omega) (by omega)
    (profile_ok L k).1 (fun _ _ _ => le_rfl)

theorem family_from_profile (law : IsPSet L) (D M x : ℕ)
    (find : ∀ p, x < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        8 ≤ k ∧ ∃ a b, 1 ≤ a ∧ a+Early.horizon k ≤ k ∧ a+b < k ∧ k ≤ b^D ∧
          (3*M+1)*runBound L k a b < M*b) : Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none D M x
  obtain ⟨t,ht,hk,a,b,ha,left,fit,wide,low⟩ := find p g hp o m hm
  let k := p^(m*t+1)
  have above := after_profile law hk ha left fit (profile_ok L k).1 (fun _ _ _ => le_rfl)
  have le : Ends.edges (Ends.atHeap L k) a (a+b) ≤ runBound L k a b := by
    exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) above)
  exact (not_lt.mpr (le_trans (bs t ht a b ha fit wide) (Nat.mul_le_mul_left _ le))) low

#print axioms profile_ok
#print axioms earliest
#print axioms no_late
#print axioms after_profile
#print axioms whole_profile
#print axioms family_from_profile
end BCert.Row12.Powers
