import CrossingRates
import ThirdGame

/-! If Family fails, the high change rate would have to hold
simultaneously at every observation time certified by the older row. -/
namespace BCert.CrossingTime
open Window Row12 Row12.Warm Row12.Powers Row12.Progression Row12.UnitRows
variable {L : Set Pos} {k a n D M j : ℕ}

def Slow (L : Set Pos) (k D M : ℕ) :=
  ∃ j a n, Band k j a ∧ Tail L k j a ∧ a+n+j+9 ≤ k ∧ k ≤ n^D ∧
    (3*M+1)*changes (Travel.sample L k (j-1)) a n ≤ M*n

theorem high (law : IsPSet L) (pos : 0 < M) (wide : 0 < D)
    (h : Third L k D (2*M)) (p : Band k j a)
    (ready : Tail L k j a) (right : a+n+j+9 ≤ k) (length : k ≤ n^D) :
    M*n < (3*M+1)*changes (Travel.sample L k (j-1)) a n := by
  have l := p.late
  have b := p.fit
  have z := p.left
  have x := h a n (by omega) (by omega) length
  rw [← sameCount,chosen_variation law p ready right] at x
  have nn : 0 < n := by
    by_contra bad
    rw [show n=0 by omega,zero_pow (by omega : D ≠ 0)] at length
    omega
  have u := Nat.mul_pos pos nn
  have positive : 0 < changes (Travel.sample L k (j-1)) a n := by
    by_contra bad
    rw [Nat.eq_zero_of_not_pos bad,Nat.mul_zero,Nat.mul_assoc] at x
    omega
  ring_nf at x ⊢
  omega

theorem per_course (law : IsPSet L) (none : ¬ Family) (base : Course) :
    ∃ s : Course, s.finer base ∧
    ∀ D : ℕ, 0 < D → ∃ m : ℕ, 0 < m ∧
    ∀ M : ℕ, 0 < M → ∃ B : ℕ, ∀ p, B < p → p.Prime → s.has p →
      ∀ t, 0 < t → ¬ Slow L (p^(m*t+1)) D M := by
  obtain ⟨s,sub,rows⟩ := perClass law none base
  refine ⟨s,sub,fun D wide => ?_⟩
  obtain ⟨m,hm,allM⟩ := rows D
  refine ⟨m,hm,fun M pos => ?_⟩
  obtain ⟨B,large⟩ := allM (2*M)
  refine ⟨B,fun p gt hp mem t ht low => ?_⟩
  obtain ⟨j,a,n,p0,tail,right,length,small⟩ := low
  exact (not_lt.mpr small) (high law pos wide (large p gt hp mem t ht) p0 tail right length)

theorem from_slow (law : IsPSet L) (base : Course)
    (test : ∀ s : Course, s.finer base → ∃ D, 0 < D ∧
      ∀ m : ℕ, 0 < m → ∃ M, 0 < M ∧
      ∀ B : ℕ, ∃ p, B < p ∧ p.Prime ∧ s.has p ∧
        ∃ t, 0 < t ∧ Slow L (p^(m*t+1)) D M) : Family := by
  by_contra none
  obtain ⟨s,sub,forced⟩ := per_course law none base
  obtain ⟨D,hd,allm⟩ := test s sub
  obtain ⟨m,hm,highM⟩ := forced D hd
  obtain ⟨M,hM,allB⟩ := allm m hm
  obtain ⟨B,must⟩ := highM M hM
  obtain ⟨p,gt,hp,mem,t,ht,low⟩ := allB B
  exact must p gt hp mem t ht low

#print axioms high
#print axioms per_course
#print axioms from_slow
end BCert.CrossingTime
