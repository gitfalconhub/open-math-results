import PulseCore
import FlowSeparate

/-! Identify all six surface coordinates with actual game readings. -/
namespace BCert.Counterflow
open BCert.Row12 BCert.Row12.Horizon BCert.Row12.Powers
variable {L : Set Pos} {k a : ℕ}

theorem beforePrior (L : Set Pos) (k a j : ℕ) :
    (read L k a).E 0 3 (22+2*j) ↔ Travel.sample L k (k/3-1) (a+j) := by
  simp only [read,excerpt,col,Nat.sub_zero,Travel.sample,Travel.slot]
  rw [show fastTime k-1-3=2*(k/3-1) by unfold fastTime;omega, Nat.mul_comm (2*(k/3-1))]
  rw [show 2*k*(2*(k/3-1))+2*(a+1)+(22+2*j)-24 =
    2*k*(2*(k/3-1))+2*(a+j) by omega]
  rfl

theorem stay (law : IsPSet L) (hk : 12 ≤ k) (dv : k%3 ≠ 0)
    (lo : 17 ≤ a) (hi : a+19 ≤ width k)
    (west : earlyLower L k (a+3)) (off : ¬earlyUpper L k (a+3))
    (left : ¬earlyLower L k (a+4)) (on : earlyLower L k (a+5))
    (lit : earlyUpper L k (a+5)) (bare : ¬earlyFill L k (a+5))
    (right : ¬earlyLower L k (a+6)) :
    ¬ Travel.sample L k (k/3-1) (a+4) ∧ Travel.sample L k (k/3-1) (a+5) ∧
    ¬ Travel.sample L k (k/3-1) (a+6) := by
  have fit : a+6 < k := by unfold width at hi;omega
  have up (j : ℕ) (h : j ≤ 6) := upper_read (a:=a) (j:=j) law hk (by omega) (by omega)
  obtain ⟨u,v,z⟩ := stayCore (read L k a) (rules (temperature law) (strip dv lo hi))
    ((prior L k a 3).mpr west) (fun h => off ((up 3 (by decide)).mp h))
    (fun h => left ((prior L k a 4).mp h)) ((prior L k a 5).mpr on)
    ((up 5 (by decide)).mpr lit)
    (fun h => bare ((see (a:=a) (j:=5) law hk (by omega) (by omega)).mp h))
    (fun h => right ((prior L k a 6).mp h))
  exact ⟨fun h => u ((beforePrior L k a 4).mpr h),
    (beforePrior L k a 5).mp v,fun h => z ((beforePrior L k a 6).mpr h)⟩

#print axioms beforePrior
#print axioms stay
end BCert.Counterflow
