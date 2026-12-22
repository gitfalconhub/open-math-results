import LeastPairSeeds
import Reflect

/-! The period-24 example for (7,12) is due to yuka30240, Left to Solve
board note #2764487. This file checks the triple row from column 18 and
excludes every positive multiple of 24. The finite induction is adapted
from OddGoodRows.lean, using the original game recurrence. -/

namespace BCert.LeastPair
open EvenRay (triple options)
open Multiset
variable {L : Set Pos} {a b n : ℕ}

theorem periodic_bit (k : ℕ) (hi : 18≤n) : bit k (n+24) = bit k n := by
  unfold bit
  rw [if_neg (by omega : ¬n+24<18),if_neg (by omega : ¬n<18),Nat.add_mod_right,
    show (n+24)%4=n%4 by omega]

private def trial (a b n : ℕ) : Bool :=
  decide (n≤b) || (bit (a+b) n == (!bit b n && !bit (a+b) (n-a) && !bit (a+b) (n-b)))

set_option maxRecDepth 4096 in
private theorem checked (h : Core a b) : (List.range 54).all (trial a b) = true := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem bit_step (h : Core a b) (hn : b<n) :
    bit (a+b) n = (!bit b n && !bit (a+b) (n-a) && !bit (a+b) (n-b)) := by
  have lo : a<b ∧ b≤12 := by unfold Core at h;omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n<54
    · have t := List.all_eq_true.mp (checked h) n (List.mem_range.mpr e)
      simpa only [trial,decide_eq_false (by omega : ¬n≤b),Bool.false_or,beq_iff_eq] using t
    have p := ih (n-24) (by omega) (by omega)
    have q (j : ℕ) (hj : 30≤j) :
        bit (a+b) (j+24) = bit (a+b) j ∧ bit b (j+24) = bit b j ∧
        bit (a+b) (j+24-a) = bit (a+b) (j-a) ∧
        bit (a+b) (j+24-b) = bit (a+b) (j-b) := by
      rw [show j+24-a=j-a+24 by omega,show j+24-b=j-b+24 by omega]
      exact ⟨periodic_bit _ (by omega),periodic_bit _ (by omega),
        periodic_bit _ (by omega),periodic_bit _ (by omega)⟩
    have v := q (n-24) (by omega)
    rw [Nat.sub_add_cancel (by omega : 24≤n)] at v
    rw [v.1,v.2.1,v.2.2.1,v.2.2.2]
    exact p

private theorem reverse (L : Set Pos) (a b n : ℕ) :
    triple L a b n ↔ triple L b a n := by
  unfold triple
  rw [cons_swap b a]

private theorem base (law : IsPSet L) (pn : 0<n) :
    triple L 1 2 n ↔ bit 3 n = true := by
  unfold triple
  rw [cons_swap n 2,cons_swap n 1,cons_swap 2 1]
  change BacherTriple.tri 1 2 n ∈ L ↔ _
  rw [BacherTriple.triple_outcome law (by decide : 0<2) pn]
  simp [bit]
  constructor
  · rintro ⟨e,u⟩
    by_contra bad
    have c : n ≡ 2 [MOD 2*2] := by change n%4=2; omega
    have p : PairWindow.pair n 2 ∈ L := by rw [PairWindow.swap];exact u
    exact PairWindow.diag law 2 (by decide)
      ((PairWindow.pair_same law (by decide : 0<2) pn (by decide) c).mp p)
  intro good
  refine ⟨by omega,?_⟩
  have c : n ≡ 4 [MOD 2*2] := by change n%4=0; exact good
  have p : PairWindow.pair 4 2 ∈ L := by
    rw [show 4=2+2 by decide,PairWindow.subtract law 2 2 (by decide) (by decide)]
    exact PairWindow.diag law 2 (by decide)
  have v := (PairWindow.pair_same law (by decide : 0<2) pn (by decide) c).mpr p
  rw [PairWindow.swap] at v
  exact v

private theorem lift (law : IsPSet L) (h : Core a b)
    (child : ∀ n : ℕ, 0<n → (triple L a (b-a) n ↔ bit b n = true))
    (n : ℕ) (pn : 0<n) : triple L a b n ↔ bit (a+b) n = true := by
  have size : 0<a ∧ a<b := by unfold Core at h;omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n≤b
    · exact seeds law h pn low
    have hi : b<n := by omega
    have A := child n pn
    have B := ih (n-a) (by omega) (by omega)
    have C := ih (n-b) (by omega) (by omega)
    rw [options law size.1 size.2 hi,bit_step h hi]
    simp only [A,B,C]
    simp [and_assoc]

theorem exact_row (law : IsPSet L) (pn : 0<n) :
    triple L 7 12 n ↔ bit 19 n = true := by
  have q23 := lift law (a:=2) (b:=3) (by unfold Core; decide +kernel)
    (fun j pj => (reverse L 2 1 j).trans (base law pj))
  have q25 := lift law (a:=2) (b:=5) (by unfold Core; decide +kernel) q23
  have q57 := lift law (a:=5) (b:=7) (by unfold Core; decide +kernel)
    (fun j pj => (reverse L 5 2 j).trans (q25 j pj))
  exact lift law (a:=7) (b:=12) (by unfold Core; decide +kernel)
    (fun j pj => (reverse L 7 5 j).trans (q57 j pj)) n pn

theorem period24 (law : IsPSet L) (hi : 18≤n) :
    triple L 7 12 (n+24) ↔ triple L 7 12 n := by
  rw [exact_row law (by omega : 0<n+24),exact_row law (by omega : 0<n),periodic_bit 19 hi]

theorem no24 (law : IsPSet L) {m : ℕ} (pos : 0 < m) :
    ¬EvenRay.triple L 7 12 (24*m) := by
  rw [exact_row law (by omega : 0<24*m)]
  have eq : (24*m)%24=0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_right _ _)
  unfold bit
  rw [if_neg (by decide : ¬(19:ℕ)=3),if_neg (by omega : ¬24*m<18),eq]
  decide +kernel

#print axioms exact_row
#print axioms period24
#print axioms no24
end BCert.LeastPair
