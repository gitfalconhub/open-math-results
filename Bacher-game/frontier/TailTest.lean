import TailFour
import CoreHistory

/-!
The prefix restriction and a quantitative finite-state bound give a
single test per scale. The explicit endpoint is far too big for a
direct computation. Any certified earlier start of periodicity works.
-/
namespace BCert.Chain
open Magnify Multiset
variable {L : Set Pos} {x s c d b : ℕ}

def endpoint (x : ℕ) : ℕ := 2^((x+1)*(4*x+1)*(4*x))

theorem endpoint_pos (x : ℕ) : 0 < endpoint x := Nat.pow_pos (by decide)

/-- Common factor and all nonempty subsets reduced to one column. -/
theorem fourthColumn (law : IsPSet L) (pd : 0 < d) (px : 0 < x)
    (ex : x%2=0) (pc : 0 < c) :
    Good (members [8*c*d*x,4*d*x,d*x,d]) ↔ Q L x (4*x) (8*c*x) := by
  rw [fourthGood law pd px ex pc,fourthPrefix law px ex pc]

/-- From any certified periodic tail, just the first test in it is needed. -/
theorem testFromPeriod (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    {j p : ℕ} (pp : 0 < p)
    (repeatCol : ∀ n, j ≤ n →
      (Q L x (4*x) (8*(n+p)*x) ↔ Q L x (4*x) (8*n*x)))
    (pc : 0 < c) (jc : j ≤ c) :
    Q L x (4*x) (8*c*x) ↔
      ∀ n b : ℕ, 0 < n → 0 < b → Good (members [8*n*b*x,4*b*x,b*x,b]) := by
  constructor
  · intro hit n d pn pd
    have far (m : ℕ) : Q L x (4*x) (8*(c+m*p)*x) := by
      induction m with
      | zero => simpa using hit
      | succ m ih =>
        rw [Nat.succ_mul m p,←Nat.add_assoc,repeatCol _ (by omega)]
        exact ih
    have big : n ≤ c+n*p := by
      have h := Nat.mul_le_mul_left n pp
      omega
    have g := (fourthColumn law pd px ex (by omega : 0 < c+n*p)).mpr (far n)
    exact fourthDown pd pd px ex pn big g
  intro all
  exact (fourthColumn law (by decide : 0 < 1) px ex pc).mp (all c 1 pc (by decide))

/-- A universal explicit endpoint for each fixed scale. -/
theorem oneTest (law : IsPSet L) (px : 0 < x) (ex : x%2=0) :
    Q L x (4*x) (8*endpoint x*x) ↔
      ∀ n b : ℕ, 0 < n → 0 < b → Good (members [8*n*b*x,4*b*x,b*x,b]) := by
  let S := CoreBox.anchored [4*x,x]
  have rows : CoreBox.Closed S (4*x) := by
    refine ⟨fun _ hs => CoreBox.anchored_bounds (by omega) ?_ hs,
      fun _ hs _ h => CoreBox.anchored_closed hs h⟩
    simp; omega
  have card : S.card ≤ (x+1)*(4*x+1) := by
    have h := CoreBox.anchored_size [4*x,x]
    simpa only [S,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      Nat.mul_one,Nat.succ_eq_add_one,Nat.mul_comm (4*x+1) (x+1)] using h
  have core : 4*x ::ₘ x ::ₘ 1 ::ₘ 0 ∈ S := by
    refine Finset.mem_image.mpr ⟨_,CoreBox.original [4*x,x] (by simp;omega),?_⟩
    change 1 ::ₘ 4*x ::ₘ x ::ₘ 0 = 4*x ::ₘ x ::ₘ 1 ::ₘ 0
    rw [cons_swap 1 (4*x),cons_swap 1 x]
  obtain ⟨i,p,le,pp,rule⟩ := CoreBox.period law rows (by omega : 0 < 8*x)
  have endle : i+p ≤ endpoint x :=
    le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (4*x) card))
  refine testFromPeriod (j:=i+1) law px ex pp ?_ (endpoint_pos x) (by omega)
  intro n jn
  have ok := rule n (by omega) _ core
  rw [show 8*x*(n+p)=8*(n+p)*x by ring,show 8*x*n=8*n*x by ring] at ok
  exact ok

theorem endpointGood (pd : 0 < d) (px : 0 < x) (ex : x%2=0) :
    Good (members [8*endpoint x*d*x,4*d*x,d*x,d]) ↔
      ∀ n b : ℕ, 0 < n → 0 < b → Good (members [8*n*b*x,4*b*x,b*x,b]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [fourthColumn law pd px ex (endpoint_pos x),oneTest law px ex]

#print axioms fourthColumn
#print axioms testFromPeriod
#print axioms oneTest
#print axioms endpointGood
end BCert.Chain
