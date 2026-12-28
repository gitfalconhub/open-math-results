import PowerSlice
import ManyPairs

/-!
If infinite pair compatibility fails, selected prime powers force
a positive fraction of the edges in every interval of power length
to change. All edges here compare actual game outcomes.
-/
namespace BCert.Row12.Powers
open BCert.Box Progression UnitRows Finset
open scoped Classical
variable {L : Set Pos} {k r p j d D a n : ℕ}

theorem parity (law : IsPSet L) (hk : k%2=1) (pk : 5≤k)
    (miss : ¬Partner k) (hr : 1 ≤ r) (rk : r < k) (ev : EvenInverse k r) :
    Ends.atHeap L k r ↔ r%2=0 := by
  obtain ⟨u,b,e,h,v,cong⟩ := ev
  have mk := Ends.certified law hk hr rk u e h v cong
  exact (Early.fast_probe law pk hr).trans (forced law hk miss mk)

theorem manyChanges (law : IsPSet L) (hp : p.Prime) (odd : p%2=1)
    (hj : 0 < j) (hd : 0 < d) (big : 8192*(d+1) < p)
    (large : barrier d 2048 < p) (miss : ¬Partner (p^(j*d+1)))
    (ha : 1 ≤ a) (fit : a+n < p^(j*d+1)) (wide : p^(j+2) ≤ n) :
    n ≤ 22 * Ends.edges (Ends.atHeap L (p^(j*d+1))) a (a+n) := by
  let k := p^(j*d+1)
  have pk : 5 ≤ k := le_trans (by omega : 5≤p) (Nat.le_self_pow (by omega) _)
  have hk : k%2=1 := Nat.odd_iff.mp (Nat.odd_iff.mpr odd).pow
  apply manyPairs hp odd hj hd big large wide
  intro r lo hi a' b'
  apply mem_filter.mpr
  refine ⟨mem_Ico.mpr ⟨lo,hi⟩,?_⟩
  rw [parity law hk pk miss (by omega) (by omega) a',
      parity law hk pk miss (by omega) (by omega) b']
  omega

/-- The length n counts edges, so the interval has n+1 sites. -/
def Busy (L : Set Pos) (k D : ℕ) :=
  ∀ a n, 1 ≤ a → a+n < k → k ≤ n^D →
    n ≤ 22 * Ends.edges (Ends.atHeap L k) a (a+n)

/-- The exponent D is fixed first and the prime can exceed any bound. -/
theorem frequency (law : IsPSet L) (none : ¬Family) (D b : ℕ) :
    ∃ p, b < p ∧ p.Prime ∧ p%2=1 ∧
    ∃ m, 0 < m ∧ ∀ t, 0 < t → Busy L (p^(m*t+1)) D := by
  obtain ⟨s,_,absent⟩ := emptyCourse none ⟨1,1,0,by decide,by decide,by decide⟩
  let d := D+1
  have hd : 0 < d := by unfold d;omega
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+8192*(d+1)+barrier d 2048)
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
  have h1 : 8192*(d+1) < p := lt_of_le_of_lt
    ((Nat.le_add_left _ b).trans (Nat.le_add_right _ (barrier d 2048))) gt
  have h2 : barrier d 2048 < p := lt_of_le_of_lt (Nat.le_add_left _ _) gt
  exact manyChanges law hp mem.2.1 (by omega) hd h1 h2
    (absent _ good) ha fit wide

/-- Enough to have one quiet interval on just one suitable power. -/
theorem family_of_few (law : IsPSet L) (D b : ℕ)
    (few : ∀ p, b < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ ∃ a n, 1 ≤ a ∧ a+n < p^(m*t+1) ∧ p^(m*t+1) ≤ n^D ∧
        22 * Ends.edges (Ends.atHeap L (p^(m*t+1))) a (a+n) < n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := frequency law none D b
  obtain ⟨t,ht,a,n,l,h,w,v⟩ := few p g hp o m hm
  exact (not_lt.mpr (bs t ht a n l h w)) v

theorem fromCharge (law : IsPSet L) (hk : 5≤k) (busy : Busy L k D)
    (ha : 1 ≤ a) (fit : a+n+Early.horizon k≤k) (wide : k ≤ n^D)
    {u : ℕ} (hu : 1 ≤ u) (ub : u ≤ Early.horizon k) :
    n ≤ 22 * (charge L k u a n + 2) := by
  have eq : Ends.edges (Ends.atHeap L k) a (a+n) = Ends.edges (Probe L 1 k) a (a+n) := by
    unfold Ends.edges
    congr 1
    apply filter_congr
    intro r h
    obtain ⟨l,_⟩ := mem_Ico.mp h
    rw [Ends.atHeap,Ends.atHeap,Early.fast_probe law hk (by omega),
      Early.fast_probe law hk (by omega)]
  have b := busy a n ha (by omega) wide
  rw [eq] at b
  have e := Warm.activeBound law hk ha fit hu ub
  unfold charge
  split_ifs at e <;> omega

#print axioms parity
#print axioms manyChanges
#print axioms frequency
#print axioms family_of_few
#print axioms fromCharge
end BCert.Row12.Powers
