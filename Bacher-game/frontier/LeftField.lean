import LeftCertificate
import HeapDiagonal

/-! Interpret the finite stencils in the original two-variable game.
No values are assigned outside the stencil. -/
namespace BCert.Row12.LeftCertificate
open Triangle
variable {L : Set Pos} {N a z : ℕ}

def sample (L : Set Pos) (N : ℕ) : Field where
  E a z := Row12.E L (N-a) (N+z-4)
  H a z := Row12.H L (N-a) (N+z-4)
  D a z := Row12.D L (N-a) (N+z-4)
  T a z := Row12.E L (N-a) (2*N+z-4)

def Inputs (L : Set Pos) (N : ℕ) : Prop :=
  ∀ a z, triangle a z = true →
    (E L (a+z-4) (N-a) ↔ lag a z = true) ∧
    (H L (a+z-4) (N-a) ↔ cross a z = true)

theorem tri_range (h : triangle a z = true) :
    2 ≤ a ∧ a ≤ 13 ∧ 1 ≤ z ∧ z ≤ 20 ∧ 5 ≤ a+z := by
  unfold triangle at h
  split at h <;> simp at h <;> omega

theorem closed_range (h : closed a z = true) :
    2 ≤ a ∧ a ≤ 9 ∧ 2 ≤ z ∧ z ≤ 14 := by
  unfold closed at h
  split at h <;> simp at h <;> omega

theorem atCorner (law : IsPSet L) (big : 1000 ≤ N) (even : N%2=0) :
    ((sample L N).H 3 1 → ¬(sample L N).D 4 1) ∧
    ¬(sample L N).E 2 2 ∧
    (¬(sample L N).D 3 2 → ¬(sample L N).H 3 2 → (sample L N).H 2 2) := by
  simp only [sample,show N+1-4=N-3 by omega,show N+2-4=N-2 by omega]
  have f : ¬E L (N-2) (N-2) := fun h => (show (N-2)%2≠1 by omega)
    ((cornerE law (by omega : 2 ≤ N-2)).mp h).1
  have b := onH law (by omega : 2 ≤ N-3)
  have c := onH law (by omega : 2 ≤ N-2)
  rw [show N-3-1=N-4 by omega] at b
  rw [show N-2-1=N-3 by omega] at c
  exact ⟨fun h => (b.mp h).1,f,fun d h => c.mpr ⟨d,h,f⟩⟩

theorem read_closed (law : IsPSet L) (big : 1000 ≤ N) (h : 2 ≤ a ∧ a ≤ 9 ∧ 2 ≤ z ∧ z ≤ 14) :
    (sample L N).T a z ↔ ¬(sample L N).T (a+1) z ∧
      ¬(sample L N).T a (z-1) ∧ ¬(sample L N).E a (z+a) := by
  obtain ⟨_,_,_,_⟩ := h
  have g : (2*N+z-4-1)/(N-a)=2 :=
    Nat.div_eq_of_lt_le (by omega : 2*(N-a) ≤ 2*N+z-4-1)
      (by omega : 2*N+z-4-1 < (2+1)*(N-a))
  have q := evenBan law (by omega : 0 < N-a)
    (j:=2*N+z-4-1) (by rw [g])
  simp only [sample]
  rw [stepE law (by omega) (by omega),and_iff_left q,
    show N-a-1=N-(a+1) by omega,show 2*N+z-4-1=2*N+(z-1)-4 by omega,
    show 2*N+z-4-(N-a)=N+(z+a)-4 by omega]

#print axioms tri_range
#print axioms closed_range
#print axioms atCorner
#print axioms read_closed

end BCert.Row12.LeftCertificate
