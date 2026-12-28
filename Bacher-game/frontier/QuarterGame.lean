import GameSelector
import QuarterPairs

/-!
The constant in the earlier frequency test may be replaced by
any fixed rational M/(4M+1). Both the interval exponent and
the desired constant are fixed before choosing the prime.
-/
namespace BCert.Row12.Powers
open BCert.Box Progression UnitRows Finset
open scoped Classical
variable {L : Set Pos} {k a n D M : ℕ}

def Frequent (L : Set Pos) (k D M : ℕ) :=
  ∀ a n, 1 ≤ a → a+n < k → k ≤ n^D →
    M*n ≤ (4*M+1) * Ends.edges (Ends.atHeap L k) a (a+n)

theorem nearQuarter (law : IsPSet L) (none : ¬Family) (D M b : ℕ) :
    ∃ p, b < p ∧ p.Prime ∧ p%2=1 ∧
      ∃ m, 0 < m ∧ ∀ t, 0 < t → Frequent L (p^(m*t+1)) D M := by
  obtain ⟨s,_,absent⟩ := emptyCourse none ⟨1,1,0,by decide,by decide,by decide⟩
  let d := D+1
  have hd : 0 < d := by unfold d;omega
  obtain ⟨B,count⟩ := quarterPairs M d hd
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+B+5)
  let q := s.m.totient * (2*D+1)
  have hq : 2*D+1 ≤ q := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr s.positive)
  refine ⟨p,by omega,hp,mem.2.1,q*d,Nat.mul_pos (by omega) hd,?_⟩
  intro t ht
  let j := q*t
  have hj : 2*D+1 ≤ j := le_trans hq (Nat.le_mul_of_pos_right q ht)
  have eq : q*d*t+1=j*d+1 := by unfold j;ring
  rw [eq]
  have dv : s.m.totient ∣ j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have good := retained (d:=d) s mem dv
  have small : (p^(j+2))^D < p^(j*d+1) := by
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right hp.one_lt
    unfold d
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  intro a n ha fit length
  have wide : p^(j+2) ≤ n := by
    by_contra bad
    have h := Nat.pow_le_pow_left (show n ≤ p^(j+2) by omega) D
    omega
  let k := p^(j*d+1)
  have pk : 5 ≤ k := le_trans (by omega : 5≤p) (Nat.le_self_pow (by omega) _)
  have hk : k%2=1 := Nat.odd_iff.mp (Nat.odd_iff.mpr mem.2.1).pow
  have miss := absent _ good
  apply count hp mem.2.1 (by omega) (by omega : 0 < j) wide
  intro r lo hi a' b'
  apply mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨lo,hi⟩,?_⟩
  rw [parity law hk pk miss (by omega) (by omega) a',
      parity law hk pk miss (by omega) (by omega) b']
  omega

theorem family_of_gap (law : IsPSet L) (D M b : ℕ)
    (few : ∀ p, b < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ ∃ a n, 1 ≤ a ∧ a+n < p^(m*t+1) ∧ p^(m*t+1) ≤ n^D ∧
        (4*M+1) * Ends.edges (Ends.atHeap L (p^(m*t+1))) a (a+n) < M*n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearQuarter law none D M b
  obtain ⟨t,ht,a,n,l,h,w,v⟩ := few p g hp o m hm
  exact (not_lt.mpr (bs t ht a n l h w)) v

theorem requiredAtCut (law : IsPSet L) (hk : 5 ≤ k) (forced : Frequent L k D M)
    (ha : 1 ≤ a) (fit : a+n < k) (wide : k ≤ n^D)
    {b N : ℕ} (hb : 4*k ≤ b) (loc : b-2*k+2*N=Second.atX (2*k) (endTime k) a) :
    M*n ≤ (4*M+1) * allowance L k b N :=
  le_trans (forced a n ha fit wide)
    (Nat.mul_le_mul_left _ (atCut law hk ha (by omega) hb loc))

theorem requiredUpstream (law : IsPSet L) (hk : 5 ≤ k) (forced : Frequent L k D M)
    (ha : 1 ≤ a) (fit : a+n < k) (wide : k ≤ n^D)
    {u : ℕ → ℕ} (cut : Cuts k a n u) :
    M*n + (4*M+1)*(2*lostEdges L k a n u) ≤ (4*M+1)*upstream L k a n u := by
  have h := Nat.mul_le_mul_left (4*M+1) (upstreamBound law hk ha fit cut)
  rw [Nat.mul_add] at h
  exact le_trans (Nat.add_le_add_right (forced a n ha fit wide) _) h

#print axioms nearQuarter
#print axioms family_of_gap
#print axioms requiredAtCut
#print axioms requiredUpstream
end BCert.Row12.Powers
