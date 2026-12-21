import Mathlib.Data.Nat.ModEq
import AllSeeds
import PairWindow
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

/- Reflection around multiples of a heap and the exact period of the
   simultaneous pair tests for every finite positive seed. -/
namespace PairWindow
variable {L : Set Pos} {a x y m : ℕ}

theorem shift_pair (law : IsPSet L) (pa : 0<a) (px : 0<x) (k : ℕ) :
    pair (x+2*a*k) a ∈ L ↔ pair x a ∈ L := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc,show x+2*a*k+2*a=x+2*a*k+a+a by omega,
      subtract law _ a (by omega) pa, subtract law _ a (by omega) pa,not_not,ih]

theorem pair_same (law : IsPSet L) (pa : 0<a) (px : 0<x) (py : 0<y)
    (rel : x ≡ y [MOD 2*a]) : pair x a ∈ L ↔ pair y a ∈ L := by
  have left {u v : ℕ} (p : 0<u) (q : u≤v) (h : u ≡ v [MOD 2*a]) :
      pair u a ∈ L ↔ pair v a ∈ L := by
    obtain ⟨k,rfl⟩ := (Nat.modEq_iff_exists_eq_add q).mp h
    exact (shift_pair law pa p k).symm
  rcases le_total x y with h|h
  · exact left px h rel
  · exact (left py h rel.symm).symm

private theorem inner (law : IsPSet L) (px : 0<x) (lt : x<a) :
    pair (2*a-x) a ∈ L ↔ pair x a ∉ L := by
  have E : pair (a-x) a ∈ L ↔ pair x a ∈ L := by
    rw [swap (a-x) a,swap x a]
    conv_lhs =>
      arg 2;arg 1
      rw [show a=x+(a-x) by omega]
    rw [subtract law x (a-x) px (by omega)]
    conv_rhs =>
      arg 2;arg 1
      rw [show a=(a-x)+x by omega]
    rw [subtract law (a-x) x (by omega) px,swap x (a-x)]
  rw [show 2*a-x=a-x+a by omega,subtract law _ a (by omega) (by omega)]
  exact not_congr E

/-- Opposite passing residues must be the zero residue. -/
theorem reflect (law : IsPSet L) (pa : 0<a) (px : 0<x) (py : 0<y)
    (u : pair x a ∈ L) (v : pair y a ∈ L) (div : 2*a∣x+y) : 2*a∣x := by
  let r := x%(2*a)
  have lt : r<2*a := Nat.mod_lt _ (by omega)
  have rx : r ≡ x [MOD 2*a] := Nat.mod_modEq _ _
  by_contra ne
  have pr : 0<r := Nat.pos_of_ne_zero (fun z => ne (Nat.dvd_of_mod_eq_zero z))
  have cy : 2*a-r ≡ y [MOD 2*a] := by
    apply Nat.ModEq.add_left_cancel' r
    rw [Nat.add_sub_of_le lt.le]
    exact (dvd_refl _).modEq_zero_nat.trans (div.modEq_zero_nat.symm.trans (rx.symm.add_right _))
  have h := (pair_same law pa pr px rx).mpr u
  have q := (pair_same law pa (by omega) py cy).mpr v
  rcases lt_trichotomy r a with l|e|l
  · exact (inner law pr l).mp q h
  · rw [e] at h;exact diag law _ pa h
  have J := (inner law (by omega : 0<2*a-r) (by omega : 2*a-r<a)).mp
  rw [show 2*a-(2*a-r)=r by omega] at J
  exact J h q

def PairAdd (L : Set Pos) (S : Finset ℕ) (x : ℕ) : Prop :=
  ∀ a ∈ S, pair x a ∈ L

/-- If a one-sided arithmetic progression of successes contains a term
    divisible by every 2a, then its step is also divisible by every 2a. -/
theorem aligned (law : IsPSet L) {S : Finset ℕ} (pos : ∀ a ∈ S, 0<a)
    (px : 0<x) (div : ∀ a ∈ S, 2*a∣x)
    (roll : ∀ k, PairAdd L S (x+m*k)) :
    ∀ a ∈ S, 2*a∣m := by
  intro a ha
  have pa := pos a ha
  have H : 2*a ∣ (x+m*1)+(x+m*(2*a-1)) := by
    rw [show (x+m*1)+(x+m*(2*a-1))=x+x+2*a*m by
      conv_rhs => rw [Nat.mul_comm (2*a) m,show 2*a=(2*a-1)+1 by omega,Nat.mul_succ]
      omega]
    exact Nat.dvd_add (Nat.dvd_add (div a ha) (div a ha)) (dvd_mul_right _ _)
  have D := reflect law pa (by omega) (by omega) (roll 1 a ha) (roll (2*a-1) a ha) H
  rw [mul_one] at D
  exact (Nat.dvd_add_iff_right (div a ha)).mpr D

/-- The positive translations preserving the pair filter, even eventually,
    are precisely the multiples of the lcm of the doubled entries. -/
theorem period_iff (law : IsPSet L) (S : Finset ℕ) (pos : ∀ a ∈ S, 0<a) (m : ℕ) :
    (∃ N, ∀ x ≥ N, PairAdd L S (x+m) ↔ PairAdd L S x) ↔ S.lcm (fun a => 2*a) ∣ m := by
  let D := S.lcm (fun a => 2*a)
  have pd : 0<D := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun a ha => by have := pos a ha;omega))
  rw [Finset.lcm_dvd_iff]
  constructor
  · rintro ⟨N,rec⟩
    let t := D*(N+1)
    have ht : N<t := Nat.lt_of_lt_of_le (Nat.lt_succ_self N)
      (by simpa [t] using Nat.mul_le_mul_right (N+1) (show 1≤D from pd))
    have dv : ∀ a ∈ S, 2*a∣t :=
      fun _ h => dvd_mul_of_dvd_left (Finset.dvd_lcm h) _
    apply aligned law pos (show 0<t by omega) dv
    intro k
    induction k with
    | zero =>
      simp only [mul_zero,add_zero]
      intro a h
      have pp := pos a h
      have base : pair (2*a) a ∈ L := by
        rw [two_mul,subtract law a a pp pp]
        exact diag law a pp
      exact (pair_same law pp (by omega : 0<t) (by omega)
        ((dv a h).modEq_zero_nat.trans (dvd_refl _).modEq_zero_nat.symm)).mpr base
    | succ k ih =>
      rw [Nat.mul_succ, ←Nat.add_assoc,rec _ (by omega)]
      exact ih
  · intro h
    refine ⟨1,fun x hx => forall_congr' fun a => forall_congr' fun ha => ?_⟩
    exact pair_same law (pos a ha) (by omega) hx
      (by simpa using (h a ha).modEq_zero_nat.add_left x)

#print axioms reflect
#print axioms aligned
#print axioms period_iff
end PairWindow
