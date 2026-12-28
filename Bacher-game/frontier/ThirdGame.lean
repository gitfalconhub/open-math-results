import ThirdLower
import SuffixGame

/-!
Force changes at any fixed rate below one third on all large
prime-power blocks in a single reduced class. The exponent step
may be fixed before the rate is chosen.
-/
namespace BCert.Row12.Powers
open BCert.Box Progression UnitRows Finset
open scoped Classical
variable {L : Set Pos} {k a n D M : ℕ}

def Third (L : Set Pos) (k D M : ℕ) :=
  ∀ a n, 1 ≤ a → a+n < k → k ≤ n^D →
    M*n ≤ (3*M+1) * Ends.edges (Ends.atHeap L k) a (a+n)

theorem perClass (law : IsPSet L) (none : ¬Family) (base : Course) :
    ∃ s : Course, s.finer base ∧
    ∀ D : ℕ, ∃ m : ℕ, 0 < m ∧
    ∀ M : ℕ, ∃ B : ℕ, ∀ p, B < p → p.Prime → s.has p →
      ∀ t, 0 < t → Third L (p^(m*t+1)) D M := by
  obtain ⟨s,sub,absent⟩ := emptyCourse none base
  refine ⟨s,sub,?_⟩
  intro D
  let d := D+1
  have hd : 0 < d := by unfold d;omega
  let q := s.m.totient * (2*D+1)
  have hq : 2*D+1 ≤ q := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr s.positive)
  refine ⟨q*d,Nat.mul_pos (by omega) hd,?_⟩
  intro M
  obtain ⟨B,count⟩ := thirdLower M d hd
  refine ⟨B+5,?_⟩
  intro p gt hp mem t ht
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
  unfold Ends.edges
  apply count hp mem.2.1 (by omega) (by omega : 0 < j) wide
  intro r lo up mark
  exact parity law hk pk miss (by omega) (by omega) mark

theorem nearThird (law : IsPSet L) (none : ¬Family) (D M b : ℕ) :
    ∃ p, b < p ∧ p.Prime ∧ p%2=1 ∧
      ∃ m, 0 < m ∧ ∀ t, 0 < t → Third L (p^(m*t+1)) D M := by
  obtain ⟨s,_,rows⟩ := perClass law none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨m,pm,allM⟩ := rows D
  obtain ⟨B,test⟩ := allM M
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+B)
  exact ⟨p,by omega,hp,mem.2.1,m,pm,test p (by omega) hp mem⟩

/-- Both the interval exponent and the frequency may depend on the
class. The frequency can even depend on the chosen exponent step. -/
theorem family_from_class (law : IsPSet L) (base : Course)
    (gap : ∀ s : Course, s.finer base →
      ∃ D, ∀ m, 0 < m → ∃ M, ∀ B : ℕ, ∃ p, B < p ∧ p.Prime ∧ s.has p ∧
        ∃ t, 0 < t ∧ ∃ a n, 1 ≤ a ∧ a+n < p^(m*t+1) ∧ p^(m*t+1) ≤ n^D ∧
          (3*M+1)*Ends.edges (Ends.atHeap L (p^(m*t+1))) a (a+n) < M*n) :
    Family := by
  by_contra none
  obtain ⟨s,sub,rows⟩ := perClass law none base
  obtain ⟨D,g⟩ := gap s sub
  obtain ⟨m,pm,allM⟩ := rows D
  obtain ⟨M,find⟩ := g m pm
  obtain ⟨B,test⟩ := allM M
  obtain ⟨p,h,hp,mem,t,ht,a,n,ha,fit,wide,v⟩ := find B
  exact (not_lt.mpr (test p h hp mem t ht a n ha fit wide)) v

theorem suffixThird (law : IsPSet L) (hk : 5 ≤ k) (forced : Third L k D M)
    {b : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) (fit : a+n < k) (wide : k ≤ n^D) :
    M*n ≤ (3*M+1)*suffixCost L k b a n :=
  le_trans (forced a n ha fit wide)
    (Nat.mul_le_mul_left _ (suffixBound law hk hb ha n))

/-- A concrete sufficient condition with the whole ordinary word. -/
theorem family_from_thirty (law : IsPSet L) (c : ℕ)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        5 ≤ k ∧ ∃ b, 1 ≤ b ∧ 10*suffixCost L k b 1 (k-2) < 3*(k-2)) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := nearThird law none 2 3 c
  obtain ⟨t,ht,hk,b,hb,ok⟩ := low p g hp o m hm
  let j := p^(m*t+1)
  have h1 : j ≤ (j-2)^2 := by
    rw [sq]
    have u : 2*(j-2) ≤ (j-2)*(j-2) := Nat.mul_le_mul_right _ (by unfold j;omega)
    unfold j at *
    omega
  exact (not_lt.mpr (suffixThird law hk (bs t ht) hb (by decide : 1 ≤ 1)
    (by unfold j;omega : 1+(j-2)<p^(m*t+1)) h1)) ok

#print axioms perClass
#print axioms nearThird
#print axioms family_from_class
#print axioms suffixThird
#print axioms family_from_thirty
end BCert.Row12.Powers
