import GridRules

namespace BCert.GridProof
open Multiset

/-! A rectangle of bits laid out in consecutive rows. The certificate
checker reads all the cells of the same table in parallel. -/
def pix (t x y : Nat) := t.testBit (640*x+y) = true

def combine (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => combine f n ||| f n

def rows (n : Nat) (f : Nat → Nat) :=
  combine (fun i => (f i &&& (2^640-1)) <<< (640*i)) n

theorem combined (f : Nat → Nat) (n j : Nat) :
    (combine f n).testBit j = true ↔ ∃ i, i<n ∧ (f i).testBit j = true := by
  induction n with
  | zero => simp [combine]
  | succ n ih =>
    rw [combine,Nat.testBit_or,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨i,h,u⟩|u)
      · exact ⟨i,by omega,u⟩
      exact ⟨n,by omega,u⟩
    rintro ⟨i,h,u⟩
    by_cases e : i=n
    · exact .inr (e ▸ u)
    exact .inl ⟨i,by omega,u⟩

variable {n x y : Nat}

theorem at_rows (f : Nat → Nat) (hx : x<n) (hy : y<640) :
    pix (rows n f) x y ↔ (f x).testBit y = true := by
  simp only [pix,rows,combined,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  constructor
  · rintro ⟨i,_,a,b,c⟩
    have h : i=x := by omega
    subst i
    simpa using b
  exact fun h => ⟨x,hx,by omega,by simpa using h,by omega⟩

theorem at_vertical (t d : Nat) (hy : y<640) :
    pix (t <<< (640*d)) x y ↔ d≤x ∧ pix t (x-d) y := by
  simp only [pix,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : d≤x
  · rw [show 640*x+y-640*d=640*(x-d)+y by omega]
    simp [h,show 640*x+y≥640*d by omega]
  simp [h,show ¬640*x+y≥640*d by omega]

def mask (n : Nat) := ((1 : Nat) <<< (640*n))-1

def fits (t b n : Nat) := ((t ^^^ b) &&& mask n) = mask n

theorem at_fits {t b : Nat} (h : fits t b n) (hx : x<n) (hy : y<640) :
    pix t x y ↔ ¬ pix b x y := by
  have k := congrArg (fun a : Nat => a.testBit (640*x+y)) h
  have e : 640*x+y < 640*n := by omega
  simp only [mask,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_xor,e,decide_true,Bool.and_true] at k
  unfold pix
  cases ht : t.testBit (640*x+y) <;> cases hb : b.testBit (640*x+y) <;>
    simp_all only [Bool.false_eq_true,not_true_eq_false,not_false_eq_true,Bool.xor_false,
      Bool.xor_true,Bool.not_true,Bool.not_false,iff_self]

#print axioms at_rows
#print axioms at_fits
end BCert.GridProof
