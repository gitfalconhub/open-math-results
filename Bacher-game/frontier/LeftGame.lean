import LeftRules
import LeftLags
import LeftHigh
import Hollows

/-! Two obstructions in the first sample at the same arithmetic scale.
Both are unconditional consequences of the multiset definition. -/
namespace BCert.Row12.LeftCertificate
open Triangle
variable {L : Set Pos} {N a z : ℕ}

theorem High.stencil (law : IsPSet L) (big : 1000 ≤ N) (align : 110880 ∣ N) :
    High.Laws (sample L N) := by
  have ht {a z} (h : High.triangle a z = true) :
      2 ≤ a ∧ a ≤ 13 ∧ 1 ≤ z ∧ z ≤ 20 ∧ 5 ≤ a+z := by
    simp [High.triangle] at h
    omega
  have hc {a z} (h : High.closed a z = true) :
      2 ≤ a ∧ a ≤ 9 ∧ 2 ≤ z ∧ z ≤ 14 := by
    simp [High.closed] at h
    omega
  exact ⟨fun _ _ h => readE law big (High.inputs law big align h).1 (ht h),
    fun _ _ h => readH law big (ht h),
    fun _ _ h => readD law big (High.inputs law big align h).2 (ht h),
    fun _ _ h => read_closed law big (hc h)⟩

theorem left_both (law : IsPSet L) (big : 1000 ≤ N) (align : 110880 ∣ N) :
    (E L (N-2) (2*N) → E L (N-2) (2*N+4) → E L (N-2) (2*N+2)) ∧
    (E L (N-2) (2*N+8) → E L (N-2) (2*N+10)) := by
  have first := left_three law big (by omega)
    (fun _ _ h => inputs law big align h)
  have second := High.force (High.stencil law big align)
  simp only [sample,show 2*N+12-4=2*N+8 by omega,show 2*N+14-4=2*N+10 by omega] at second
  exact ⟨first,second⟩

/-- In W₁ the entries at 2 and 4 force 3. Also 6 forces 7. -/
theorem first_sample (law : IsPSet L) {k : ℕ} (align : 55440 ∣ k+1) :
    (Travel.sample L k 1 2 → Travel.sample L k 1 4 → Travel.sample L k 1 3) ∧
    (Travel.sample L k 1 6 → Travel.sample L k 1 7) := by
  have h := Nat.le_of_dvd (show 0 < k+1 by omega) align
  have p := left_both law (by omega : 1000 ≤ 2*(k+1)) (by omega)
  rw [show 2*(k+1)-2=2*k by omega] at p
  unfold Travel.sample Travel.slot
  rw [show 2*k*(2*1)+2*2=2*(2*(k+1)) by omega,
    show 2*k*(2*1)+2*4=2*(2*(k+1))+4 by omega,
    show 2*k*(2*1)+2*3=2*(2*(k+1))+2 by omega,
    show 2*k*(2*1)+2*6=2*(2*(k+1))+8 by omega,
    show 2*k*(2*1)+2*7=2*(2*(k+1))+10 by omega]
  exact p

theorem separated (law : IsPSet L) {k : ℕ} (align : 55440 ∣ k+1) :
    ¬Warm.Hollow (Travel.sample L k 1) 3 ∧ ¬Warm.Hollow (Travel.sample L k 1) 7 := by
  obtain ⟨p,q⟩ := first_sample law align
  exact ⟨fun a => a.2.1 (p a.1 a.2.2),fun b => b.2.1 (q b.1)⟩

#print axioms High.stencil
#print axioms left_both
#print axioms first_sample
#print axioms separated

end BCert.Row12.LeftCertificate
