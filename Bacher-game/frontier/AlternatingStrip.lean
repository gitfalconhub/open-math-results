import Progression
import Mathlib.Data.Nat.Factorial.Basic

/-!
Under failure of two-addition existence, arbitrarily long prescribed patterns
would have to occur on whole arithmetic progressions in the four-heap game.
No row or pair predicate occurs in the resulting test.
-/
namespace BCert.Row12.Progression
open Multiset
open PairWindow (pair swap subtract)
variable {L : Set Pos} {D M k n r : ℕ}

/-- A late sample, taken at exactly the representative in Reversed. -/
def Probe (L : Set Pos) (D k r : ℕ) : Prop :=
  4*(D*(r+2*k*(D*k+1))) ::ₘ 4*(D*k) ::ₘ 2 ::ₘ 1 ::ₘ 0 ∈ L

/-- Two alternating strings on either side of the zero residue, with a
    repeated zero just to its left. -/
def Strip (L : Set Pos) (D k n : ℕ) : Prop :=
  ¬Probe L D k (2*k) ∧ ∀ r, 0 < r → r ≤ n →
    (Probe L D k r ↔ r%2=1) ∧ (Probe L D k (2*k-r) ↔ r%2=0)

theorem reflected (law : IsPSet L) (pr : 0<r) (rk : r<k) :
    pair k (2*k-r) ∈ L ↔ pair k r ∉ L := by
  have pk : 0<k := by omega
  have hk : 0<k-r := by omega
  have a : pair k (k-r) ∈ L ↔ pair r (k-r) ∉ L := by
    simpa only [show r+(k-r)=k by omega] using subtract law r (k-r) pr hk
  have b : pair k r ∈ L ↔ pair (k-r) r ∉ L := by
    simpa only [show k-r+r=k by omega] using subtract law (k-r) r hk pr
  rw [show 2*k-r=k-r+k by omega,swap k _,subtract law _ _ hk pk,
    swap (k-r) k, a, b, swap r (k-r)]

private theorem pair_shift (law : IsPSet L) (pr : 0<r) (j : ℕ) :
    pair (1+2*r*j) r ∈ L ↔ pair 1 r ∈ L := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,show 1+(2*r*j+2*r)=1+2*r*j+r+r by omega,
      subtract law _ _ (by omega) pr,subtract law _ _ (by omega) pr,not_not,ih]

private theorem singlePair (law : IsPSet L) (pr : 0<r) :
    pair 1 r ∈ L ↔ r%2=0 := by
  constructor
  · intro hit
    by_contra odd
    by_cases e : r=1
    · exact PairWindow.diag law 1 (by decide) (e ▸ hit)
    have prev : pair 1 (r-1) ∈ L := by
      have hh := BacherTriple.even_ratio_pair law (by decide : 0<1) (by omega : 0<r-1) (by omega)
      rw [Nat.one_mul] at hh
      exact hh
    rw [swap,show r=r-1+1 by omega,subtract law _ 1 (by omega) (by decide),
      swap] at hit
    exact hit prev
  · intro even
    have hh := BacherTriple.even_ratio_pair law (by decide : 0<1) pr even
    rw [Nat.one_mul] at hh
    exact hh

theorem strip_of_reversed (law : IsPSet L) (rev : Reversed L D M)
    (nk : n<k) (ek : k ≡ 1 [MOD 2*M])
    (all : ∀ r, 0<r → r≤n → ∃ j, k=1+2*r*j) :
    Strip L D k n := by
  have pk : 0<k := by omega
  have flip (r : ℕ) (hr : 0<r) : Probe L D k r ↔ pair k r ∉ L :=
    rev k r pk hr ek
  constructor
  · intro h
    have hh := (flip _ (by omega)).mp h
    rw [swap,show 2*k=k+k by omega,subtract law k k pk pk] at hh
    exact hh (PairWindow.diag law k pk)
  intro r pr rn
  obtain ⟨j,hj⟩ := all r pr rn
  have bit : pair k r ∈ L ↔ r%2=0 := by
    rw [hj,pair_shift law pr,singlePair law pr]
  rw [flip r pr,flip (2*k-r) (by omega),reflected law pr (by omega : r<k),bit]
  omega

/-- One fixed spacing D works for every length. At each length all indices
    on an infinite progression carry the specified two-sided pattern. -/
theorem arbitrary_strips (law : IsPSet L) (none : ¬Family) :
    ∃ D, 0<D ∧ ∀ n : ℕ, ∃ h, n<h ∧
      ∀ t : ℕ, 0<t → Strip L D (1+h*t) n := by
  obtain ⟨D,M,pd,pm,_,rev,_⟩ := obstruction law none
  refine ⟨D,pd,fun n => ?_⟩
  let h := 2*M*n.factorial*(n+1)
  have hp : 1 ≤ 2*M*n.factorial :=
    Nat.mul_pos (by omega) (Nat.factorial_pos n)
  have nh : n<h := by
    have m := Nat.mul_le_mul_right (n+1) hp
    unfold h
    omega
  refine ⟨h,nh,fun t pt => ?_⟩
  have lt : n < 1+h*t := by
    have gt := Nat.mul_le_mul_left h pt
    omega
  have eq : 1+h*t ≡ 1 [MOD 2*M] := by
    rw [show 1+h*t = 2*M*(n.factorial*(n+1)*t)+1 by unfold h; ring]
    exact Nat.ModEq.modulus_mul_add
  apply strip_of_reversed law rev lt eq
  intro r pr rn
  obtain ⟨u,hu⟩ := Nat.dvd_factorial pr rn
  refine ⟨M*u*(n+1)*t,?_⟩
  unfold h
  rw [hu]
  ring

/-- It suffices to break the patterns at one length per spacing, at one
    index of every proposed progression. -/
theorem family_of_strip_breaks (law : IsPSet L)
    (test : ∀ D : ℕ, 0<D → ∃ n : ℕ, ∀ h : ℕ, n<h →
      ∃ t : ℕ, 0<t ∧ ¬Strip L D (1+h*t) n) : Family := by
  by_contra none
  obtain ⟨D,pd,all⟩ := arbitrary_strips law none
  obtain ⟨n,miss⟩ := test D pd
  obtain ⟨h,nh,every⟩ := all n
  obtain ⟨t,pt,bad⟩ := miss h nh
  exact bad (every t pt)

#print axioms reflected
#print axioms strip_of_reversed
#print axioms arbitrary_strips
#print axioms family_of_strip_breaks
end BCert.Row12.Progression
