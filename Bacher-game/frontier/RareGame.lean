import OddTally
import StripGame
import ExactYes

/-!
The upper bound is exponential in the requested length.
A start is an odd site with h successive odd-site successes.
Their intervening even answers do not matter.
-/
namespace BCert.Row12.Powers
open BCert.Box BCert.Second BCert.Second.Trace Progression UnitRows Finset
open BCert.Row12.Warm
open scoped Classical

variable {L : Set Pos} {k D a h n r : ℕ}

theorem exactPinOne (law : IsPSet L) (hk : 5≤k) (hr : 1≤r) (up : r<k) :
    value (field L) (2*k) 1 (endTime k) r ↔ upstreamOne L k r :=
  exact_yes (secondLaws law) (by omega) hr (by omega) (by unfold endTime;omega)

noncomputable def oddStrings (L : Set Pos) (k h a n : ℕ) :=
  (rowBlocks (Ends.atHeap L k) a n h).card

/-- Countable without reading the target row. -/
noncomputable def predictedStrings (L : Set Pos) (k h a n w : ℕ) :=
  (rowBlocks (value (field L) (2*k) w (endTime k)) a n h).card

theorem pinToHeap (law : IsPSet L) (hk : 5≤k) (w : ℕ)
    (hit : value (field L) (2*k) w (endTime k) r) : Ends.atHeap L k r := by
  have h := (scan_sound (secondLaws law) (dRule law) (by omega : 4≤2*k)
    w (atX (2*k) (endTime k) r)).2 hit
  change E L (2*k) (atX (2*k) (endTime k) r) at h
  unfold E at h
  rw [show 2*(2*k)=4*k by ring,
      show 2*atX (2*k) (endTime k) r=4*(2*k*Early.horizon k+r) by
        unfold atX endTime;ring] at h
  exact h

theorem predictCount (law : IsPSet L) (hk : 5≤k) (w a n h : ℕ) :
    predictedStrings L k h a n w ≤ oddStrings L k h a n := by
  apply card_le_card
  intro x u
  obtain ⟨range,odd,fit,bits⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨range,odd,fit,fun r hr => pinToHeap law hk w (bits r hr)⟩

def RareStrings (L : Set Pos) (k D h K : ℕ) :=
  ∀ a n, 1≤a → a+2*n≤k → k≤(2*n)^D →
    (K*2^h+1)*oddStrings L k h a n ≤ (K+1)*n

theorem rareClass (law : IsPSet L) (none : ¬Family) (base : Course) :
    ∃ s : Course, s.finer base ∧
    ∀ D : ℕ, ∃ m : ℕ, 0 < m ∧
    ∀ h K : ℕ, 0 < h → ∃ B : ℕ, ∀ p, B < p → p.Prime → s.has p →
      ∀ t, 0 < t → RareStrings L (p^(m*t+1)) D h K := by
  obtain ⟨s,sub,absent⟩ := emptyCourse none base
  refine ⟨s,sub,?_⟩
  intro D
  let d := D+1
  have hd : 0 < d := by unfold d;omega
  let q := s.m.totient * (2*D+1)
  have hq : 2*D+1 ≤ q := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr s.positive)
  refine ⟨q*d,Nat.mul_pos (by omega) hd,?_⟩
  intro h K hh
  obtain ⟨B,count⟩ := fewStrings d h K hd hh
  refine ⟨B+5,?_⟩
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
  intro a n ha fit length
  unfold oddStrings
  apply count hp mem.2.1 (by omega) (by omega : 0 < j) (wide length)
  intro r lo up odd hit mark
  have z := (parity law hk pk miss (by omega) (by omega) mark).mp hit
  omega

theorem family_from_strings (law : IsPSet L) (D b : ℕ)
    (find : ∀ m, 0 < m → ∃ h K, 0 < h ∧ ∀ p, b < p → p.Prime → p%2=1 →
      ∃ t, 0 < t ∧ let k := p^(m*t+1);
        ∃ a n, 1≤a ∧ a+2*n≤k ∧ k≤(2*n)^D ∧ (K+1)*n < (K*2^h+1)*oddStrings L k h a n) :
    Family := by
  by_contra none
  obtain ⟨s,_,rows⟩ := rareClass law none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨m,pm,allH⟩ := rows D
  obtain ⟨h,K,hh,check⟩ := find m pm
  obtain ⟨B,test⟩ := allH h K hh
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+B)
  obtain ⟨t,ht,a,n,ha,fit,wide,greater⟩ := check p (by omega) hp mem.2.1
  exact (not_lt.mpr (test p (by omega) hp mem t ht a n ha fit wide)) greater

#print axioms exactPinOne
#print axioms pinToHeap
#print axioms predictCount
#print axioms rareClass
#print axioms family_from_strings
end BCert.Row12.Powers
