import Row12Period
import Row12All

namespace BCert.Row12
open PairWindow (pair)
variable {L : Set Pos} {p q : ℕ}

/-- The test on a single pair of additions repeats after 2p in the
    normalized coordinate q. The halfway point negates both tests. -/
theorem compare (law : IsPSet L) (hp : 0<p) (hq : T (2*p)≤2*q) :
    (pair p (q+p) ∈ L ↔ pair p q ∉ L) ∧
    (E L (2*p) (2*(q+p)) ↔ ¬E L (2*p) (2*q)) := by
  have lt := large (by omega : 0<2*p) hq
  have mid := tail law (by omega : 0<2*p) (by omega : T (2*p)≤2*(q+p))
  rw [Phase,if_neg (by omega),if_neg (by omega),show 2*(q+p)-2*p=2*q by omega] at mid
  refine ⟨?_,mid.1⟩
  rw [PairWindow.swap,PairWindow.subtract law q p (by omega) hp,PairWindow.swap]

/-- For additions 4p and 4q to the seed 1,2 there are just two
    tests. At the next lift along the same residue both are negated. -/
theorem opposite (law : IsPSet L) (hp : 0<p) (hq : T (2*p)≤2*q) :
    Good (members [4*(q+p),4*p,2,1]) ↔ pair p q ∉ L ∧ ¬E L (2*p) (2*q) := by
  have lt := large (by omega : 0<2*p) hq
  obtain ⟨a,b⟩ := compare law hp hq
  rw [joint_iff law hp (by omega : p<q+p),a,b]

/-- Every sufficiently late residue class modulo p admits alternating
    lifts or none at all. -/
theorem either_lift (law : IsPSet L) (hp : 0<p) (hq : T (2*p)≤2*q) :
    (Good (members [4*q,4*p,2,1]) ∨ Good (members [4*(q+p),4*p,2,1])) ↔
      (pair p q ∈ L ↔ E L (2*p) (2*q)) := by
  classical
  have lt := large (by omega : 0<2*p) hq
  rw [joint_iff law hp (by omega : p<q),opposite law hp hq]
  exact ⟨fun h => h.elim (fun s => iff_of_true s.1 s.2) (fun s => iff_of_false s.1 s.2),
    fun h => if a : pair p q ∈ L then Or.inl ⟨a,h.mp a⟩ else Or.inr ⟨a,mt h.mpr a⟩⟩

theorem joint_period (law : IsPSet L) (hp : 0<p) (hq : T (2*p)≤2*q) :
    Good (members [4*(q+2*p),4*p,2,1]) ↔ Good (members [4*q,4*p,2,1]) := by
  classical
  have lt := large (by omega : 0<2*p) hq
  obtain ⟨a,b⟩ := compare law hp hq
  rw [show q+2*p=q+p+p by omega,opposite law hp (by omega : T (2*p)≤2*(q+p)),
    joint_iff law hp (by omega : p<q),a,b,not_not,not_not]

theorem exclusive (law : IsPSet L) (hp : 0<p) (hq : T (2*p)≤2*q)
    (yes : Good (members [4*q,4*p,2,1])) : ¬Good (members [4*(q+p),4*p,2,1]) := by
  have lt := large (by omega : 0<2*p) hq
  rw [opposite law hp hq]
  exact fun bad => bad.1 (((joint_iff law hp (by omega : p<q)).mp yes).1)

#print axioms compare
#print axioms either_lift
#print axioms joint_period
#print axioms exclusive

end BCert.Row12
