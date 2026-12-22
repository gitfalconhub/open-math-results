import OddFamilyBase
import OddFamilyCount

/- Exact cardinality among the 2a lifts modulo 2ad for d=3a+1. -/
namespace BCert.OddFamily
open PairWindow (pair)
open OddRow (Bridge FromOdd)
variable {L : Set Pos} {a d k x J : ℕ}

noncomputable def successful (k a d x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (2*a)).filter (fun i => Pass k a d (x+d*i))

theorem mem_successful {i : ℕ} : i ∈ successful k a d x ↔
    i<2*a ∧ Good (members [k*(x+d*i),k*d,k*a]) := by
  classical
  unfold successful
  rw [Finset.mem_filter,Finset.mem_range]
  rfl

open scoped Classical in
theorem count (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (bound : d≤J) (cols : Bridge L a d J) (high : J<x) :
    (successful k a d x).card = if Agree L a d x then (a+1)/2 else 0 := by
  unfold successful
  rw [Finset.card_filter]
  change (∑ i ∈ Finset.range (2*a), bit (Pass k a d (x+d*i))) = _
  rw [splitPairs]
  by_cases good : Agree L a d x
  · have ex := good.1
    let y := if pair x d ∈ L then x else x+d
    have py : 0<y := by unfold y;split <;> omega
    have ey : y%2=0 := by unfold y;split <;> omega
    rw [if_pos good,←progressed_count law oa py ey]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [lift_iff law hk oa hd bound cols high (2*i),
      lift_iff law hk oa hd bound cols high (2*i+1)]
    have e1 : x+d*(2*i)=x+2*(3*a+1)*i := by rw [hd];ring
    have e2 : x+d*(2*i+1)=x+d+2*(3*a+1)*i := by rw [hd];ring
    by_cases q : pair x d ∈ L <;>
      simp [bit,y,good,q,show (2*i)%2=0 by omega,show (2*i+1)%2=1 by omega,e1,e2]
  rw [if_neg good]
  apply Finset.sum_eq_zero
  intro i _
  rw [lift_iff law hk oa hd bound cols high (2*i),
    lift_iff law hk oa hd bound cols high (2*i+1)]
  simp [bit,good]

theorem period (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (bound : d≤J) (cols : Bridge L a d J) (high : J<x) :
    Pass k a d (x+2*a*d) ↔ Pass k a d x := by
  have first := lift_iff law hk oa hd bound cols high 0
  have last := lift_iff law hk oa hd bound cols high (2*a)
  rw [Nat.mul_zero,Nat.add_zero] at first
  rw [Nat.mul_comm d (2*a),PairWindow.shift_pair law (by omega : 0<a)
    (by omega : 0<x) d,show (2*a)%2=0%2 by omega] at last
  exact last.trans first.symm

open scoped Classical in
theorem scaled (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (bound : d≤J) (prev : FromOdd L a (2*a+1) J) :
    Good (members [k*d,k*a]) ∧
    (∀ x>J, Good (members [k*(x+2*a*d),k*d,k*a]) ↔ Good (members [k*x,k*d,k*a])) ∧
    (∀ x>J, (successful k a d x).card =
      if Agree L a d x then (a+1)/2 else 0) := by
  have cols := bridge law oa hd bound prev
  exact ⟨base law hk oa hd,fun _ h => period law hk oa hd bound cols h,
    fun _ h => count law hk oa hd bound cols h⟩

#print axioms count
#print axioms period
#print axioms scaled
end BCert.OddFamily
