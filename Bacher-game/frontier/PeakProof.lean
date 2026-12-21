import PeakSmall
import EvenSeeds

/- For the seed 6,36 only the progression z=5+6n is used.
   The triple rows are checked from their initial positions and the
   exact subtraction rule. No hypothesis on any other residue class. -/
namespace BCert.SixPeak
open Multiset
open PairWindow (pair)
open Fourfold (row)
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def bit (j n : ℕ) := (coeff j).testBit (n%64)
def column (n : ℕ) := 5+6*n

def follows (j n : ℕ) : Bool :=
  if n<j then smallPeek [column n,6*j,6] == some (bit j n)
  else if j=2 then (bit 2 n == (decide ((n-2)%2=0) && !bit 2 (n-2)))
  else (bit j n == !(bit (j-1) n || bit j (n-1) || bit j (n-j)))

theorem check :
    ((List.range' 2 5).all fun j => (List.range 70).all (follows j)) = true := by
  decide +kernel

theorem shift (j n : ℕ) : bit j (n+64) = bit j n := by
  simp only [bit,Nat.add_mod_right]

theorem all_follow (j n : ℕ) (hj : 2≤j) (hJ : j≤6) : follows j n = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<70
    · exact List.all_eq_true.mp (List.all_eq_true.mp check j (memRange hj (by omega)))
        n (List.mem_range.mpr small)
    let m := n-64
    have eqn : m+64=n := by dsimp [m];omega
    have high : 6 ≤ m := by omega
    have old := ih m (by omega)
    rw [←eqn]
    simp only [follows,if_neg (show ¬m+64<j by omega),if_neg (show ¬m<j by omega),
      show m+64-2=m-2+64 by omega,show m+64-1=m-1+64 by omega,
      show m+64-j=m-j+64 by omega,show (m-2+64)%2=(m-2)%2 by omega,shift] at old ⊢
    exact old

variable {L : Set Pos}

theorem pair_column (law : IsPSet L) (n : ℕ) :
    pair (column n) 6 ∈ L ↔ n%2=0 := by
  induction n with
  | zero =>
    have h := small_sound law _ [5,6] true rfl
      (by decide +kernel : smallPeek [5,6] = some true)
    exact iff_of_true (h.mpr rfl) rfl
  | succ n ih =>
    rw [show column (n+1) = column n + 6 by unfold column;omega,
      PairWindow.subtract law _ _ (by unfold column;omega) (by decide),ih]
    omega

theorem exact_column (law : IsPSet L) (j n : ℕ) (hj : 2≤j) (hJ : j≤6) :
    row L 6 (6*j) (column n) ↔ bit j n=true := by
  induction j using Nat.strong_induction_on generalizing n with
  | h j earlier =>
    induction n using Nat.strong_induction_on with
    | h n self =>
      have chk := all_follow j n hj hJ
      by_cases small : n<j
      · rw [follows, if_pos small] at chk
        exact small_sound law _ [column n,6*j,6] _ rfl (beq_iff_eq.mp chk)
      rw [follows,if_neg small] at chk
      by_cases eq2 : j=2
      · subst j
        rw [if_pos rfl] at chk
        have h := DoublePeriod.triple_shift law (by decide : 0<6)
          (show 0<column (n-2) by unfold column;omega)
        rw [show column (n-2)+2*6=column n by unfold column;omega,pair_column law] at h
        change row L 6 (6*2) (column n) ↔ (n-2)%2=0 ∧ ¬row L 6 (6*2) (column (n-2)) at h
        rw [h,self (n-2) (by omega),beq_iff_eq.mp chk]
        simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.not_eq_true]
      rw [if_neg eq2] at chk
      have e := Fourfold.rule law (by decide : 0<6) (show 6<6*j by omega)
        (show 6*j<column n by unfold column; omega)
      rw [show 6*j-6=6*(j-1) by omega,show column n-6=column (n-1) by unfold column;omega,
        show column n-6*j=column (n-j) by unfold column;omega] at e
      rw [e,earlier (j-1) (by omega) n (by omega) (by omega),
        self (n-1) (by omega),self (n-j) (by omega),beq_iff_eq.mp chk]
      simp only [Bool.not_eq_true',Bool.or_eq_false_iff,Bool.not_eq_true,and_assoc]

#print axioms exact_column

open EvenSeeds (Fresh)
open PairWindow (pair)

theorem special (i : ℕ) : Fresh 6 6 (column (12*i)) ↔ bit 6 (12*i)=true := by
  obtain ⟨L,law⟩ := exists_game
  have A := (pair_column law (12*i)).mpr (by omega)
  have B0 : pair 5 36 ∈ L := (small_sound law _ [5,36] true rfl
    (by decide +kernel : smallPeek [5,36] = some true)).mpr rfl
  have B : pair (column (12*i)) (6*6) ∈ L := by
    rw [show column (12*i)=5+2*(6*6)*i by unfold column;omega]
    exact (PairWindow.shift_pair law (by decide) (by decide) i).mpr B0
  rw [EvenSeeds.criterion law (by decide) (by decide) (by decide)
    (show 0<column (12*i) by unfold column;omega),exact_column law 6 (12*i) (by decide) (by decide)]
  simp only [A,B,true_and]

theorem contrast (k : ℕ) :
    Fresh 6 6 (5+1152*k) ∧ ¬Fresh 6 6 (581+1152*k) := by
  rw [show 5+1152*k=column (12*(16*k)) by unfold column;omega,
      show 581+1152*k=column (12*(8+16*k)) by unfold column;omega,
      special,special]
  unfold bit
  rw [show (12*(16*k))%64=0 by omega,show (12*(8+16*k))%64=32 by omega]
  decide +kernel

theorem not_576 :
    ¬∃ N, ∀ z≥N, Fresh 6 6 (z+576) ↔ Fresh 6 6 z := by
  rintro ⟨N,F⟩
  obtain ⟨A,B⟩ := contrast N
  apply B
  rw [show 581+1152*N=5+1152*N+576 by omega]
  exact (F _ (by omega)).mpr A

#print axioms contrast
#print axioms not_576
end BCert.SixPeak
