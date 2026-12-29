import BitScanPacking
import BitScanRefine
import BeyondShort

namespace BCert.BitScan
open Second Window Row12 Row12.Warm Row12.Neighbors.Six.Extra Row12.Progression
variable {L : Set Pos} {p : Field} {k a n b c r T : ℕ}

theorem Scan.isSaved {f : ℕ → Tag} (cert : Scan f a (a+n) r) :
    Saved f a n r := by
  have z := cert.pack
  rwa [Nat.add_sub_cancel_left] at z

theorem Scan.improves {s : ℕ} (le : b≤c)
    (newer : Scan (site p k T b) a (a+n) r) (older : Scan (site p k T c) a (a+n) s) :
    s≤r := optimal newer (earlier le older.isSaved)

theorem direct (law : IsPSet L) (cert : Saved (site (field L) k T b) a n r) :
    changes (Travel.sample L k T) a n + r ≤ n :=
  upper ⟨E L (2*k),reads law k T b⟩ cert

theorem gameBound (law : IsPSet L) (cert : Scan (site (field L) k T b) a (a+n) r) :
    changes (Travel.sample L k T) a n + r ≤ n :=
  direct law cert.isSaved

/-- A sufficient upper test on the two short intervals. The cutoff is free. -/
theorem shortTest (law : IsPSet L) (N u : ℕ)
    (test : ∀ p : ℕ, u < p → p.Prime → p%360=359 → N < p →
      ∃ T a b r : ℕ, p/3-1≤T ∧ a%120=51 ∧ a+40≤N ∧
        ((13≤r ∧ Scan (site (field L) p T b) a (a+20) r) ∨
         (13≤r ∧ Scan (site (field L) p T b) (a+20) (a+20+20) r) ∨
         (25≤r ∧ Scan (site (field L) p T b) a (a+40) r))) :
    Family := by
  by_contra none
  obtain ⟨d,_,ps⟩ := twoTwenties law none N
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  have h := all 0
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  obtain ⟨T,a,b,r,late,start,fit,bound⟩ := test p gt hp md h.1
  obtain ⟨left,right⟩ := h.2 T a late start fit
  rcases bound with ⟨_,q⟩|⟨_,q⟩|⟨_,q⟩
  · have z := gameBound law q
    omega
  · have z := gameBound law q
    omega
  have z := gameBound law q
  rw [adjacent _ a 20 20] at z
  omega

#print axioms Scan.isSaved
#print axioms Scan.improves
#print axioms direct
#print axioms gameBound
#print axioms shortTest
end BCert.BitScan
