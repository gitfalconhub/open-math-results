import LeftField

/-! The local proof certificate is applied only after deriving its
hypotheses from the legal game and its specific small-index lags. -/
namespace BCert.Row12.LeftCertificate
open Triangle
variable {L : Set Pos} {N a z : ℕ}

theorem readE (law : IsPSet L) (big : 1000 ≤ N) {b : Bool}
    (data : E L (a+z-4) (N-a) ↔ b = true)
    (h : 2 ≤ a ∧ a ≤ 13 ∧ 1 ≤ z ∧ z ≤ 20 ∧ 5 ≤ a+z) :
    if b then ¬(sample L N).E a z else
      ((sample L N).E a z ↔ ¬(sample L N).E (a+1) z ∧
        ¬(sample L N).E a (z-1) ∧ ¬(sample L N).H a (z-1)) := by
  obtain ⟨_,_,_,_,_⟩ := h
  have eq := edgeE law (by omega : 2 ≤ N-a) (by omega : N-a < N+z-4)
  rw [show N-a-1=N-(a+1) by omega,show N+z-4-1=N+(z-1)-4 by omega,
    show N+z-4-(N-a)=a+z-4 by omega,data] at eq
  simp only [sample,eq]
  split <;> rename_i c <;> simp [c]

theorem readH (law : IsPSet L) (big : 1000 ≤ N)
    (h : 2 ≤ a ∧ a ≤ 13 ∧ 1 ≤ z ∧ z ≤ 20 ∧ 5 ≤ a+z) :
    (sample L N).H a z ↔ ¬(sample L N).D (a+1) z ∧ ¬(sample L N).H (a+1) z ∧
      ¬(sample L N).H a (z-1) ∧ ¬(sample L N).E a z := by
  obtain ⟨_,_,_,_,_⟩ := h
  simp only [sample]
  rw [bandH law (by omega) (by omega) (by omega),
    show N-a-1=N-(a+1) by omega,show N+z-4-1=N+(z-1)-4 by omega]

theorem readD (law : IsPSet L) (big : 1000 ≤ N) {b : Bool}
    (data : H L (a+z-4) (N-a) ↔ b = true)
    (h : 2 ≤ a ∧ a ≤ 13 ∧ 1 ≤ z ∧ z ≤ 20 ∧ 5 ≤ a+z) :
    if b then ¬(sample L N).D a z else
      ((sample L N).D a z ↔ ¬(sample L N).D (a+1) z ∧
        ¬(sample L N).D a (z-1) ∧ ¬(sample L N).H a z) := by
  obtain ⟨_,_,_,_,_⟩ := h
  have eq := edgeD law (by omega : 2 ≤ N-a) (by omega : N-a < N+z-4)
  rw [show N-a-1=N-(a+1) by omega,show N+z-4-1=N+(z-1)-4 by omega,
    show N+z-4-(N-a)=a+z-4 by omega,data] at eq
  simp only [sample,eq]
  split <;> rename_i c <;> simp [c]

theorem stencil (law : IsPSet L) (big : 1000 ≤ N) (even : N%2=0)
    (data : Inputs L N) : Laws (sample L N) := by
  obtain ⟨r,s,t⟩ := atCorner law big even
  exact ⟨r,s,t,fun a z h => readE law big (data a z h).1 (tri_range h),
    fun _ _ h => readH law big (tri_range h),
    fun a z h => readD law big (data a z h).2 (tri_range h),
    fun _ _ h => read_closed law big (closed_range h)⟩

theorem left_three (law : IsPSet L) (big : 1000 ≤ N) (even : N%2=0)
    (data : Inputs L N) (h : E L (N-2) (2*N)) (g : E L (N-2) (2*N+4)) :
    E L (N-2) (2*N+2) := by
  have r := fill (stencil law big even data)
  simp only [sample,show 2*N+4-4=2*N by omega,show 2*N+8-4=2*N+4 by omega,
    show 2*N+6-4=2*N+2 by omega] at r
  exact r h g

#print axioms readE
#print axioms readH
#print axioms readD
#print axioms stencil
#print axioms left_three

end BCert.Row12.LeftCertificate
