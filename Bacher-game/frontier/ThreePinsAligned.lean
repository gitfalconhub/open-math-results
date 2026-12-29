import ThreePins
import ThreePinsTable
import SecondGame
import FlowAlign

/-!
Two aligned first-sample implications.  The hypotheses are the actual
P-set law and a finite collection of ordinary integer divisibilities.
No assertion on a later sample is used.
-/
namespace BCert.Row12.Neighbors

variable {L : Set Pos} {n N k : ℕ}

private theorem entry (law : IsPSet L) {x y : ℕ} (px : 0<x) (py : 0<y)
    (small : x≤136) (bound : y≤3521) :
    P L x y ↔ ThreePinsTable.bit x y = true :=
  (Warm.nonzero L px py).symm.trans
    (ThreePinsTable.exactBit (Warm.laws law) x y (by omega) bound (.inl small))

/-- The six crossed entries in the finite strip, in paired coordinates. -/
theorem initialPins (law : IsPSet L) :
    E L 54 1078 ∧ E L 56 1228 ∧ H L 60 1312 ∧
    E L 62 1486 ∧ E L 64 1532 ∧ H L 68 1760 := by
  unfold E H
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply (entry law (by decide) (by decide) (by decide) (by decide)).mpr
    decide +kernel

private theorem residue {i c v : ℕ} (div : i ∣ k+1) (small : c ≤ k)
    (base : 2*i ∣ v+2*(c+1)) :
    2*(k-c) ≡ v [MOD 2*i] := by
  apply Nat.ModEq.add_right_cancel' (2*(c+1))
  rw [show 2*(k-c)+2*(c+1)=2*(k+1) by omega]
  exact (Nat.modEq_zero_iff_dvd.mpr (Nat.mul_dvd_mul_left 2 div)).trans
    (Nat.modEq_zero_iff_dvd.mpr base).symm

/-- A nondecreasing first sample at 26 and 30.  Even the size condition
is automatic under these six finite divisibilities. -/
theorem initialEdges (law : IsPSet L) (a : 54 ∣ k+1) (b : 56 ∣ k+1) (c : 60 ∣ k+1)
    (d : 62 ∣ k+1) (e : 64 ∣ k+1) (f : 68 ∣ k+1) :
    (Travel.sample L k 1 26 → Travel.sample L k 1 27) ∧
    (Travel.sample L k 1 30 → Travel.sample L k 1 31) := by
  have big : 2887 ≤ k := by
    have m := (by decide : Nat.Coprime 64 31).mul_dvd_of_dvd_of_dvd e
      (dvd_trans (by decide : 31 ∣ 62) d)
    have h := (by decide : Nat.Coprime (64*31) 27).mul_dvd_of_dvd_of_dvd m
      (dvd_trans (by decide : 27 ∣ 54) a)
    exact Nat.le_of_succ_le_succ ((by decide : 2887+1 ≤ 64*31*27).trans
      (Nat.le_of_dvd (Nat.succ_pos k) h))
  obtain ⟨f1,f2,f3,f4,f5,f6⟩ := initialPins law
  have h1 := (Warm.liftPair law (by decide : 0<54) (by decide : Early.onset 54≤1078)
    (by clear * - big; omega : 1078≤2*(k-0)) (residue a (by clear * - big; omega) (by decide))).1.mpr f1
  have h2 := (Warm.liftPair law (by decide : 0<56) (by decide : Early.onset 56≤1228)
    (by clear * - big; omega : 1228≤2*(k-1)) (residue b (by clear * - big; omega) (by decide))).1.mpr f2
  have h3 := (Warm.liftPair law (by decide : 0<60) (by decide : Early.onset 60≤1312)
    (by clear * - big; omega : 1312≤2*(k-3)) (residue c (by clear * - big; omega) (by decide))).2.mpr f3
  have h4 := (Warm.liftPair law (by decide : 0<62) (by decide : Early.onset 62≤1486)
    (by clear * - big; omega : 1486≤2*(k-0)) (residue d (by clear * - big; omega) (by decide))).1.mpr f4
  have h5 := (Warm.liftPair law (by decide : 0<64) (by decide : Early.onset 64≤1532)
    (by clear * - big; omega : 1532≤2*(k-1)) (residue e (by clear * - big; omega) (by decide))).1.mpr f5
  have h6 := (Warm.liftPair law (by decide : 0<68) (by decide : Early.onset 68≤1760)
    (by clear * - big; omega : 1760≤2*(k-3)) (residue f (by clear * - big; omega) (by decide))).2.mpr f6
  exact ⟨LeftCertificate.ThreePins.firstSample (s:=27) law (by decide)
    (by clear * - big; change 4624 ≤ 2*(k+1); omega) h1 h2 h3,
    LeftCertificate.ThreePins.firstSample (s:=31) law (by decide)
    (by clear * - big; change 5776 ≤ 2*(k+1); omega) h4 h5 h6⟩

/-- Aligned arithmetic already supplies all six divisors at N ≥ 10. -/
theorem Align.firstEdges (a : Align n N) (law : IsPSet L) (fit : 10≤N) :
    (Travel.sample L (2*n+1) 1 26 → Travel.sample L (2*n+1) 1 27) ∧
    (Travel.sample L (2*n+1) 1 30 → Travel.sample L (2*n+1) 1 31) := by
  have d (j : ℕ) (lo : 0<j) (hi : j≤34) : 2*j ∣ 2*n+1+1 := by
    rw [show 2*n+1+1=2*(n+1) by omega]
    exact dvd_mul_of_dvd_right (a.divides j lo (by omega)) _
  exact initialEdges law (d 27 (by decide) (by decide)) (d 28 (by decide) (by decide))
    (d 30 (by decide) (by decide)) (d 31 (by decide) (by decide))
    (d 32 (by decide) (by decide)) (d 34 (by decide) (by decide))

#print axioms initialPins
#print axioms initialEdges
#print axioms Align.firstEdges
end BCert.Row12.Neighbors
