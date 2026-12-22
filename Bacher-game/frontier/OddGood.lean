import OddGoodLifts

/- An exact d-wide test for unbounded individual admissions on a fixed
   scale. The test is independent of the scale. -/
namespace BCert.OddGood
open PairWindow (pair)
open EvenRay (triple)
open OddRow (Bridge FromOdd)
variable {L : Set Pos} {d k x J : ℕ}

def Viable (L : Set Pos) (d J : ℕ) : Prop :=
  ∃ x>J, x≤J+d ∧ Agree L d x

private theorem agree_shift (law : IsPSet L) (hd : d%6=4)
    (cols : Bridge L 3 d J) (high : J<x) : Agree L d (x+d) ↔ Agree L d x := by
  unfold Agree
  rw [show (x+d)%2=x%2 by omega,PairWindow.subtract law x d (by omega) (by omega)]
  by_cases e : x%2=0
  · rw [cols.flip x high e]
    by_cases p : pair x d ∈ L <;> simp [e,p]
  simp [e]

theorem wide (law : IsPSet L) (hd : d%6=4) (cols : Bridge L 3 d J)
    (high : J<x) (ok : Agree L d x) : Viable L d J := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases le : x≤J+d
    · exact ⟨x,high,le,ok⟩
    have e := agree_shift law hd cols (by omega : J<x-d)
    rw [Nat.sub_add_cancel (by omega)] at e
    exact ih (x-d) (by omega) (by omega) (e.mp ok)

theorem many (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (cols : Bridge L 3 d J) (high : J<x) (yes : Pass k d x) (i : ℕ) :
    Pass k d (x+6*d*i) := by
  induction i with
  | zero => simpa using yes
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,period law hk hd bound cols (by omega : J<x+6*d*i)]
    exact ih

theorem criterion (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (cols : Bridge L 3 d J) :
    (∀ N, ∃ y>N, Pass k d y) ↔ Viable L d J := by
  classical
  constructor
  · intro all
    obtain ⟨x,hx,yes⟩ := all J
    obtain ⟨e,_,p,t⟩ := (test law hk hd bound cols.gone hx).mp yes
    exact wide law hd cols hx ⟨e,iff_of_true p t⟩
  rintro ⟨x,hx,_,ok⟩ N
  have card := count law hk hd bound cols hx
  rw [if_pos ok] at card
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0<(six k d x).card by omega)
  have hit := (mem_six.mp hi).2
  have h := Nat.le_mul_of_pos_left N (by omega : 0<6*d)
  exact ⟨x+d*i+6*d*N,by omega,many law hk hd bound cols (by omega) hit N⟩

/-- The two fixed heaps scale together with the fresh candidate.
    Every predicate in the conclusion is the actual hereditary test. -/
theorem scaled (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (prev : FromOdd L 3 (d-3) J) :
    Good (members [k*d,k*3]) ∧
    (∀ x>J, Good (members [k*(x+6*d),k*d,k*3]) ↔ Good (members [k*x,k*d,k*3])) ∧
    ((∀ N, ∃ y>N, Good (members [k*y,k*d,k*3])) ↔ Viable L d J) ∧
    (∀ x>J, (six k d x).card=2 ↔ Agree L d x) ∧
    (∀ x>J, (six k d x).card=0 ↔ ¬Agree L d x) := by
  classical
  have cols := OddRow.bridge_three law hd bound prev
  refine ⟨base law hk hd,fun _ high => period law hk hd bound cols high,
    criterion law hk hd bound cols,?_,?_⟩
  · intro x hx
    rw [count law hk hd bound cols hx]
    by_cases e : Agree L d x <;> simp [e]
  · intro x hx
    rw [count law hk hd bound cols hx]
    by_cases e : Agree L d x <;> simp [e]

#print axioms wide
#print axioms many
#print axioms criterion
#print axioms scaled
end BCert.OddGood
