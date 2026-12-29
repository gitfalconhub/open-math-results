import RightUpstream
import ThirdGame

/-! A necessary lower density for the preceding-row events,
with a single observation time for the target. -/
namespace BCert.RightFlow
open Window Row12 Row12.Warm Row12.Powers Row12.Progression Row12.UnitRows
variable {L : Set Pos} {k D M s a n : Nat}

def cheap (L : Set Pos) (k D M : Nat) :=
  ∃ s a n, 1 ≤ s ∧ s ≤ Early.horizon k ∧
    1 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧
    (6*M+1)*estimate L k a n (Early.horizon k) s ≤ M*n

theorem expensive (law : IsPSet L) (positive : 0 < M)
    (big : (40*M+10)^D + 5 < k) (h : Third L k D (4*M)) :
    ¬ cheap L k D M := by
  rintro ⟨s,a,n,hs,top,lo,hi,width,small⟩
  have lower := h a n lo hi width
  rw [←sameCount] at lower
  have z := terminal law (by omega) lo hi hs top
  have y := Nat.mul_le_mul_left (3*(4*M)+1) z
  have wide : 40*M+10 < n := by
    by_contra bad
    have a := Nat.pow_le_pow_left (show n ≤ 40*M+10 by omega) D
    omega
  have large := Nat.mul_lt_mul_of_pos_left wide positive
  ring_nf at small y lower large
  have mx : estimate L k a n (Early.horizon k) s ≤ 6*M := by omega
  have hmx := Nat.mul_le_mul_left M mx
  ring_nf at hmx
  omega

theorem courses (law : IsPSet L) (none : ¬Family) (base : Course) :
    ∃ s : Course, s.finer base ∧
    ∀ D : Nat, 0 < D → ∃ m : Nat, 0 < m ∧
      ∀ M : Nat, 0 < M → ∃ B : Nat, ∀ p, B < p → p.Prime → s.has p →
        ∀ t, 0 < t → ¬cheap L (p^(m*t+1)) D M := by
  obtain ⟨s,refine0,blocks⟩ := perClass law none base
  refine ⟨s,refine0,fun D _ => ?_⟩
  obtain ⟨m,hm,allM⟩ := blocks D
  refine ⟨m,hm,fun M positive => ?_⟩
  obtain ⟨B,large⟩ := allM (4*M)
  refine ⟨B+(40*M+10)^D+5,fun p gt hp mem t ht => ?_⟩
  have min := Nat.le_self_pow (by omega : m*t+1 ≠ 0) p
  exact expensive law positive (by omega) (large p (by omega) hp mem t ht)

theorem family_of_estimates (law : IsPSet L) (base : Course)
    (good : ∀ s : Course, s.finer base → ∃ D, 0 < D ∧
      ∀ m : Nat, 0 < m → ∃ M, 0 < M ∧
      ∀ B : Nat, ∃ p, B < p ∧ p.Prime ∧ s.has p ∧
        ∃ t, 0 < t ∧ cheap L (p^(m*t+1)) D M) : Family := by
  by_contra none
  obtain ⟨s,sub,forced⟩ := courses law none base
  obtain ⟨D,hd,allm⟩ := good s sub
  obtain ⟨m,hm,highM⟩ := forced D hd
  obtain ⟨M,hM,allB⟩ := allm m hm
  obtain ⟨B,must⟩ := highM M hM
  obtain ⟨p,gt,hp,mem,t,ht,low⟩ := allB B
  exact must p gt hp mem t ht low

#print axioms expensive
#print axioms courses
#print axioms family_of_estimates
end BCert.RightFlow
