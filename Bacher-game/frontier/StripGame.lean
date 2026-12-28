import ThirdGame
import StripBudget
import OddPressure
import LastOdd

/-!
Two tests of the preceding physical row. Either can give the
needed obstruction on each of the selected powers. The tests
may use different windows, even for a fixed prime and step.
-/
namespace BCert.Row12.Powers
open BCert.Box BCert.Second BCert.Second.Trace Progression UnitRows Finset
open BCert.Row12.Warm
open scoped Classical

variable {L : Set Pos} {k D a n M A r : ℕ}

noncomputable def savedPins (L : Set Pos) (k w a n : ℕ) :=
  savings (field L) (2*k) w (endTime k) a n

theorem actualSaved (law : IsPSet L) (hk : 5≤k) (ha : 1≤a) (n w : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+n) + savedPins L k w a n ≤ n := by
  rw [actualCount law hk ha]
  exact savings_bound (secondLaws law) (dRule law) (by omega) w a n _

def upstreamOne (L : Set Pos) (k r : ℕ) := LastOdd (field L) (2*k) (endTime k) r

noncomputable def countOnes (L : Set Pos) (k a n : ℕ) :=
  (selected (upstreamOne L k) a n 1).card

theorem actualOne (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (up : r<k)
    (test : upstreamOne L k r) : Ends.atHeap L k r := by
  have h := lastOdd_yes (p:=field L) (i:=2*k) (T:=endTime k)
    (secondLaws law) (by omega) hr (by omega) (by unfold endTime;omega) test
  change E L (2*k) (atX (2*k) (endTime k) r) at h
  unfold E at h
  rw [show 2*(2*k)=4*k by ring,
      show 2*atX (2*k) (endTime k) r=4*(2*k*Early.horizon k+r) by
        unfold atX endTime;ring] at h
  exact h

def SparseOnes (L : Set Pos) (k D A : ℕ) :=
  ∀ a n, 1≤a → a+2*n≤k → k≤(2*n)^D →
    (A+1)*2*countOnes L k a n ≤ (A+2)*n

theorem jointClass (law : IsPSet L) (none : ¬Family) (base : Course) :
    ∃ s : Course, s.finer base ∧
    ∀ D : ℕ, ∃ m : ℕ, 0 < m ∧
    ∀ M A : ℕ, ∃ B : ℕ, ∀ p, B < p → p.Prime → s.has p →
      ∀ t, 0 < t → let k := p^(m*t+1);
        Third L k D M ∧ SparseOnes L k D A := by
  obtain ⟨s,sub,absent⟩ := emptyCourse none base
  refine ⟨s,sub,?_⟩
  intro D
  let d := D+1
  have hd : 0 < d := by unfold d;omega
  let q := s.m.totient * (2*D+1)
  have hq : 2*D+1 ≤ q := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr s.positive)
  refine ⟨q*d,Nat.mul_pos (by omega) hd,?_⟩
  intro M A
  obtain ⟨B,count⟩ := thirdLower M d hd
  obtain ⟨C,thinCount⟩ := rare A d hd
  refine ⟨B+C+5,?_⟩
  intro p gt hp mem t ht
  let j := q*t
  have hj : 2*D+1 ≤ j := le_trans hq (Nat.le_mul_of_pos_right q ht)
  have eq : q*d*t+1=j*d+1 := by unfold j;ring
  rw [eq]
  have dv : s.m.totient ∣ j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have good := retained (d:=d) s mem dv
  let k := p^(j*d+1)
  have small : (p^(j+2))^D < k := by
    unfold k
    rw [← pow_mul]
    apply Nat.pow_lt_pow_right hp.one_lt
    unfold d
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega
  have wide {n : ℕ} (length : k ≤ n^D) : p^(j+2) ≤ n := by
    by_contra bad
    have h := Nat.pow_le_pow_left (show n ≤ p^(j+2) by omega) D
    omega
  have pk : 5 ≤ k := le_trans (by omega : 5≤p) (Nat.le_self_pow (by omega) _)
  have hk : k%2=1 := Nat.odd_iff.mp (Nat.odd_iff.mpr mem.2.1).pow
  have miss := absent _ good
  constructor
  · intro a n ha fit length
    unfold Ends.edges
    apply count hp mem.2.1 (by omega) (by omega : 0 < j) (wide length)
    intro r lo up mark
    exact parity law hk pk miss (by omega) (by omega) mark
  intro a n ha fit length
  unfold countOnes
  apply thinCount hp mem.2.1 (by omega) (by omega : 0 < j) (wide length) a 1 (by decide)
  intro r lo up odd mark pin
  have z := (parity law hk pk miss (by omega) (by omega) mark).mp
    (actualOne law pk (by omega) (by omega) pin)
  omega

def GoodStrip (L : Set Pos) (k D M : ℕ) :=
  ∃ a n w, 1≤a ∧ a+n<k ∧ k≤n^D ∧ (2*M+1)*n < (3*M+1)*savedPins L k w a n

def GoodOdds (L : Set Pos) (k D A : ℕ) :=
  ∃ a n, 1≤a ∧ a+2*n≤k ∧ k≤(2*n)^D ∧ (A+2)*n < (A+1)*2*countOnes L k a n

theorem oppose (law : IsPSet L) (hk : 5≤k) (forced : Third L k D M)
    (thinCount : SparseOnes L k D A) : ¬(GoodStrip L k D M ∨ GoodOdds L k D A) := by
  rintro (⟨a,n,w,ha,fit,hg,high⟩|⟨a,n,ha,fit,hg,high⟩)
  · have low := forced a n ha fit hg
    have q := Nat.mul_le_mul_left (3*M+1) (actualSaved law hk ha n w)
    rw [Nat.mul_add,show (3*M+1)*n=M*n+(2*M+1)*n by ring] at q
    omega
  exact not_lt.mpr (thinCount a n ha fit hg) high

theorem family_from_strips (law : IsPSet L) (D M A b : ℕ)
    (find : ∀ p, b < p → p.Prime → p%2=1 → ∀ m, 0 < m → ∃ t, 0 < t ∧
      let k := p^(m*t+1); GoodStrip L k D M ∨ GoodOdds L k D A) :
    Family := by
  by_contra none
  obtain ⟨s,_,rows⟩ := jointClass law none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨m,pm,allM⟩ := rows D
  obtain ⟨B,test⟩ := allM M A
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+B+5)
  obtain ⟨t,ht,hit⟩ := find p (by omega) hp mem.2.1 m pm
  have pk : 5≤p^(m*t+1) := le_trans (by omega : 5≤p) (Nat.le_self_pow (by omega) _)
  obtain ⟨changes,ones⟩ := test p (by omega) hp mem t ht
  exact oppose law pk changes ones hit

#print axioms actualSaved
#print axioms actualOne
#print axioms jointClass
#print axioms oppose
#print axioms family_from_strips
end BCert.Row12.Powers
