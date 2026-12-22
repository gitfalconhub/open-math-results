import OddGoodBase

/- Six lifts of an even input modulo d. The two d-toggles must
   agree, and the pair with 3 then leaves two of three lifts. -/
namespace BCert.OddGood
open PairWindow (pair)
open EvenRay (triple)
open OddRow (Bridge)
variable {L : Set Pos} {d k x J : ℕ}

def Agree (L : Set Pos) (d x : ℕ) : Prop :=
  x%2=0 ∧ (pair x d ∈ L ↔ triple L 3 d x)

private theorem toggles {P : ℕ → Prop}
    (flip : ∀ i, P (x+d*i+d) ↔ ¬P (x+d*i)) (i : ℕ) :
    P (x+d*i) ↔ (i%2=0 ↔ P x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,flip,ih,
      show (i+1)%2=0 ↔ ¬(i%2=0) by omega]
    by_cases p : P x <;> simp [p]

theorem lifts (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (cols : Bridge L 3 d J) (high : J<x) (i : ℕ) :
    Pass k d (x+d*i) ↔ Agree L d x ∧ (i%2=0 ↔ pair x d ∈ L) ∧ (x%6+4*i)%6≠2 := by
  have ev : (x+d*i)%2=x%2 := OddRow.parity_add (by omega) i
  have rem : (x+d*i)%6=(x%6+4*i)%6 := by
    rw [Nat.add_mod x,Nat.mul_mod d,hd,←show (4*i)%6=(4*(i%6))%6 by
      rw [Nat.mul_mod 4 i,show 4%6=4 by decide]]
    rw [Nat.add_mod (x%6) (4*i),Nat.mod_mod]
  rw [test law hk hd bound cols.gone (by omega : J<x+d*i),ev,rem]
  unfold Agree
  by_cases e : x%2=0
  · have a (j : ℕ) : pair (x+d*j+d) d ∈ L ↔ pair (x+d*j) d ∉ L :=
      PairWindow.subtract law _ d (by omega) (by omega)
    have t (j : ℕ) : triple L 3 d (x+d*j+d) ↔ ¬triple L 3 d (x+d*j) :=
      cols.flip _ (by omega) ((OddRow.parity_add (by omega : d%2=0) j).trans e)
    rw [toggles (P:=fun z => pair z d ∈ L) a i,toggles (P:=triple L 3 d) t i]
    by_cases p : pair x d ∈ L <;> by_cases v : triple L 3 d x <;>
      by_cases r : i%2=0 <;> simp [e,p,v,r]
  simp [e]

noncomputable def six (k d x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range 6).filter (fun i => Pass k d (x+d*i))

theorem mem_six {i : ℕ} : i ∈ six k d x ↔ i<6 ∧ Pass k d (x+d*i) := by
  classical
  simp [six]

private def legal (r p : ℕ) : Finset ℕ :=
  (Finset.range 6).filter (fun i => i%2=p ∧ (r+4*i)%6≠2)

private theorem count_legal {r p : ℕ} (er : r=0 ∨ r=2 ∨ r=4) (ep : p=0 ∨ p=1) :
    (legal r p).card=2 := by
  rcases er with rfl|rfl|rfl <;> rcases ep with rfl|rfl <;> decide

open scoped Classical in
theorem count (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (cols : Bridge L 3 d J) (high : J<x) :
    (six k d x).card = if Agree L d x then 2 else 0 := by
  by_cases good : Agree L d x
  · rw [if_pos good]
    have er := good.1
    by_cases p : pair x d ∈ L
    · have s : six k d x=legal (x%6) 0 := by
        ext i
        rw [mem_six,lifts law hk hd bound cols high i]
        simp [legal,good,p]
      rw [s]
      exact count_legal (by omega) (by omega)
    have s : six k d x=legal (x%6) 1 := by
      ext i
      rw [mem_six,lifts law hk hd bound cols high i]
      simp [legal,good,p,show (¬i%2=0) ↔ i%2=1 by omega]
    rw [s]
    exact count_legal (by omega) (by omega)
  rw [if_neg good,Finset.card_eq_zero]
  ext i
  rw [mem_six,lifts law hk hd bound cols high i]
  simp [good]

theorem period (law : IsPSet L) (hk : 0<k) (hd : d%6=4) (bound : d≤J)
    (cols : Bridge L 3 d J) (high : J<x) :
    Pass k d (x+6*d) ↔ Pass k d x := by
  have a := lifts law hk hd bound cols high 6
  have b := lifts law hk hd bound cols high 0
  rw [Nat.mul_comm 6 d,a]
  rw [Nat.mul_zero,Nat.add_zero] at b
  rw [b,show (x%6+4*6)%6=(x%6+4*0)%6 by omega,show 6%2=0%2 by decide]

#print axioms lifts
#print axioms count
#print axioms period
end BCert.OddGood
