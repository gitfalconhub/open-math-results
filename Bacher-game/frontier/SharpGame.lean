import SharpSlice
import OddGoodNext

/- Apply the finite-memory laws to every fresh heap k*q+r. A residue
   need not be coprime to k and need not be zero. -/
namespace BCert.SharpGrid
open EvenRay (triple)
open Multiset
open PairWindow (pair)
variable {L : Set Pos} {k r a b q : ℕ}

open scoped Classical in
noncomputable def V (L : Set Pos) (k r a b : ℕ) : Stream :=
  fun q => decide (triple L (k*a) (k*b) (k*q+r))

open scoped Classical in
noncomputable def initial (L : Set Pos) (k r : ℕ) : Stream :=
  fun q => decide (pair (k*q+r) k ∈ L)

theorem v_iff : V L k r a b q = true ↔ triple L (k*a) (k*b) (k*q+r) := by
  simp [V]

theorem initial_iff : initial L k r q = true ↔ pair (k*q+r) k ∈ L := by
  simp [initial]

private theorem inverted (b : Bool) : (!b) = true ↔ ¬(b = true) := by
  cases b <;> decide

theorem base_flip (law : IsPSet L) (hk : 0<k) (hq : 0<q) :
    initial L k r (q+1) = !(initial L k r q) := by
  have pos : 0<k*q+r := Nat.add_pos_left (Nat.mul_pos hk hq) _
  rw [Bool.eq_iff_iff,initial_iff,Nat.mul_succ,show k*q+k+r=k*q+r+k by omega,
    PairWindow.subtract law (k*q+r) k pos hk,inverted,initial_iff]

/-- Equal heaps have a deletion option, which is the pair row. -/
private theorem tied (law : IsPSet L) (hk : 0<k) {x : ℕ} (hx : 0<x) :
    triple L k k (x+k) ↔ pair (x+k) k ∉ L ∧ ¬triple L k k x := by
  have pp : ∀ u ∈ [x+k,k,k], 0<u := by simp;omega
  have e : children [x+k,k,k] = [[x,k,k],[x,k,k],[x+k,k]] := by
    simp [children,picks,play,show x≠0 by omega]
  have H := law (↑[x+k,k,k])
  simp only [move_iff _ pp,e,List.mem_cons,List.not_mem_nil,or_false] at H
  change (↑[x+k,k,k] : Pos) ∈ L ↔ _
  rw [H]
  constructor
  · intro u
    exact ⟨u _ ⟨_,.inr (.inr rfl),rfl⟩,u _ ⟨_,.inl rfl,rfl⟩⟩
  rintro ⟨p,t⟩ _ ⟨y,hy,rfl⟩
  rcases hy with rfl|rfl|rfl
  · exact t
  · exact t
  exact p

private theorem back (k r : ℕ) (le : a≤q) : k*q+r-k*a=k*(q-a)+r := by
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left k le
  omega

theorem first (law : IsPSet L) (hk : 0<k) (r : ℕ) :
    Law 1 1 (initial L k r) (V L k r 1 1) := by
  intro q hq
  have gt : k < k*q+r := by
    have := Nat.mul_lt_mul_of_pos_left hq hk
    rw [Nat.mul_one] at this
    omega
  have h := tied law hk (by omega : 0<k*q+r-k)
  rw [Nat.sub_add_cancel gt.le,show k*q+r-k=k*(q-1)+r by
    simpa using back k r (show 1≤q by omega)] at h
  rw [Bool.eq_iff_iff]
  simp only [inverted,Bool.or_eq_true,initial_iff,v_iff,Nat.mul_one,not_or,
    and_assoc,and_self]
  exact h

theorem forward (law : IsPSet L) (hk : 0<k) (r : ℕ) (pa : 0<a) (lt : a<b) :
    Law a b (V L k r a (b-a)) (V L k r a b) := by
  intro q hq
  have gt : k*b < k*q+r := by
    have := Nat.mul_lt_mul_of_pos_left hq hk
    omega
  rw [Bool.eq_iff_iff]
  simp only [inverted,Bool.or_eq_true,v_iff,not_or,and_assoc]
  rw [EvenRay.options law (Nat.mul_pos hk pa) (Nat.mul_lt_mul_of_pos_left lt hk) gt,
    back k r (lt.trans hq).le,back k r hq.le,show k*(b-a)=k*b-k*a by rw [Nat.mul_sub]]

theorem turn (law : IsPSet L) (hk : 0<k) (r : ℕ) :
    Law 3 4 (V L k r 1 3) (V L k r 3 4) := by
  have flip : V L k r 1 3 = V L k r 3 (4-3) := by
    funext q
    rw [Bool.eq_iff_iff,v_iff,v_iff]
    unfold triple
    rw [cons_swap (k*3) (k*1)]
  rw [flip]
  exact forward law hk r (by decide) (by decide)

#print axioms base_flip
#print axioms first
#print axioms forward
#print axioms turn
end BCert.SharpGrid
