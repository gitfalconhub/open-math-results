import SweepWords
import SweepGame

/-! The same prime powers give two different density lower bounds.
The prime class and exponent step precede the accuracy parameter. -/
namespace BCert.Sweep
open Window Box Row12 Row12.Powers Row12.Progression Row12.UnitRows
variable {L : Set Pos}

def Active (L : Set Pos) (k D M : ℕ) :=
  ∀ a n, 4≤a → a%2=0 → a+2*n<k → k ≤ n^D →
    2*M*n ≤ (11*M+1)*changes (Travel.sample L k (k/3)) a (2*n)

def Together (L : Set Pos) (k D M : ℕ) := 12≤k ∧ Third L k D M ∧ Active L k D M

theorem pairedClass (law : IsPSet L) (none : ¬Family) (base : Course) :
    ∃ s : Course, s.finer base ∧
    ∀ D : ℕ, ∃ m : ℕ, 0 < m ∧
    ∀ M : ℕ, ∃ B : ℕ, ∀ p, B < p → p.Prime → s.has p →
      ∀ t, 0 < t → Together L (p^(m*t+1)) D M := by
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
  let len := depth 11 2 10 M
  obtain ⟨C,patterns⟩ := Sweep.uniform len d len hd
    (by unfold len depth;omega)
  refine ⟨B+C+12,?_⟩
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
  have wide (n : ℕ) (length : p^(j*d+1) ≤ n^D) : p^(j+2) ≤ n := by
    by_contra bad
    have h := Nat.pow_le_pow_left (show n ≤ p^(j+2) by omega) D
    omega
  let k := p^(j*d+1)
  have pk : 12 ≤ k := le_trans (by omega : 12≤p) (Nat.le_self_pow (by omega) _)
  have hk : k%2=1 := Nat.odd_iff.mp (Nat.odd_iff.mpr mem.2.1).pow
  have miss := absent _ good
  refine ⟨pk,?_,?_⟩
  · intro a n ha fit length
    unfold Ends.edges
    apply count hp mem.2.1 (by omega) (by omega : 0 < j) (wide n length)
    intro r lo up mark
    exact parity law hk (by omega) miss (by omega) (by omega) mark
  intro a n lo even fit len'
  exact Play.earlier law pk hk miss lo even fit
    (patterns hp mem.2.1 (by omega) (by omega) (wide n len') a)

theorem powers (law : IsPSet L) (none : ¬Family) (D M b : ℕ) :
    ∃ p, b < p ∧ p.Prime ∧ p%2=1 ∧
      ∃ m, 0 < m ∧ ∀ t, 0 < t → Together L (p^(m*t+1)) D M := by
  obtain ⟨s,_,rows⟩ := pairedClass law none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨m,pm,allM⟩ := rows D
  obtain ⟨B,test⟩ := allM M
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+B)
  exact ⟨p,by omega,hp,mem.2.1,m,pm,test p (by omega) hp mem⟩

#print axioms pairedClass
#print axioms powers
end BCert.Sweep
