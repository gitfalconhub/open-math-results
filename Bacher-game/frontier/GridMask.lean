import GridBits

namespace BCert.GridProof
open Multiset

/-! Two shears for the moves between the two varying heaps, and
horizontal / vertical shifts for subtraction of the fixed heaps. -/
def firstCol (n : Nat) := rows n (fun _ => 2^1-1)

def upDiag (t n : Nat) :=
  let c := firstCol n
  combine (fun i => (t <<< (640*(i+1))) &&& (c <<< (i+1))) (n-1)

def leftDiag (t n : Nat) :=
  rows n (fun i => if i=0 then 0 else ((t >>> (640*i)) <<< i))

def flat (t n d : Nat) :=
  (t <<< (640*d)) ||| rows n (fun i => (t >>> (640*i)) <<< d)

def near (t n : Nat) := upDiag t n ||| leftDiag t n ||| flat t n 1

variable {n x y : Nat}

theorem at_first (hx : x<n) (hy : y<640) :
    pix (firstCol n) x y ↔ y=0 := by
  rw [firstCol,at_rows _ hx hy,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

theorem at_col (hx : x<n) (hy : y<640) {d : Nat} (hd : d<640) :
    pix (firstCol n <<< d) x y ↔ y=d := by
  rw [pix,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : d≤y
  · rw [show 640*x+y-d=640*x+(y-d) by omega,← pix,at_first hx (by omega)]
    omega
  by_cases k : x=0
  · simp [show ¬640*x+y≥d by omega,show y≠d by omega]
  rw [show 640*x+y-d=640*(x-1)+(640+y-d) by omega,←pix,
    at_first (show x-1<n by omega) (by omega)]
  omega

theorem at_up (hn : n≤640) (hx : x<n) (hy : y<640) (t : Nat) :
    pix (upDiag t n) x y ↔ 0<y ∧ y≤x ∧ pix t (x-y) y := by
  simp only [upDiag,pix,combined,Nat.testBit_and,Bool.and_eq_true]
  constructor
  · rintro ⟨i,hi,u,c⟩
    have e := (at_col hx hy (show i+1<640 by omega)).mp c
    subst y
    exact ⟨by omega,(at_vertical t (i+1) hy).mp u⟩
  rintro ⟨a,b,c⟩
  refine ⟨y-1,by omega,?_,?_⟩ <;> rw [show y-1+1=y by omega]
  · exact (at_vertical t y hy).mpr ⟨b,c⟩
  exact (at_col hx hy hy).mpr rfl

theorem at_left (hx : x<n) (hy : y<640) (t : Nat) :
    pix (leftDiag t n) x y ↔ 0<x ∧ x≤y ∧ pix t x (y-x) := by
  rw [leftDiag,at_rows _ hx hy]
  by_cases h : x=0
  · simp [h]
  simp only [if_neg h,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,pix,show 0<x by omega,true_and,ge_iff_le]

theorem at_or (a b x y : Nat) :
    pix (a ||| b) x y ↔ pix a x y ∨ pix b x y := by
  simp only [pix,Nat.testBit_or,Bool.or_eq_true]

theorem at_flat (hx : x<n) (hy : y<640) (t d : Nat) :
    pix (flat t n d) x y ↔ take (pix t) d x y := by
  rw [flat,at_or,at_vertical t d hy,at_rows _ hx hy]
  simp only [take,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,pix,ge_iff_le]

theorem at_near (hn : n≤640) (hx : x<n) (hy : y<640) (t : Nat) :
    pix (near t n) x y ↔ direct (pix t) x y := by
  rw [near,at_or,at_or,at_up hn hx hy,at_left hx hy,at_flat hx hy]
  rfl

#print axioms at_near
#print axioms at_flat
end BCert.GridProof
