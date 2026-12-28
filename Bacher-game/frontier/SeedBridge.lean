import SeedRows
import DoubleSweep

/-!
For x=3a the intermediate pile 4a produces exact quotient windows.
The window ending at (8n+5)x needs only a standard third-row outcome.
The next one uses the third row at a, at the tested offset.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {a n w i h : ℕ}

private theorem strip {m j t : ℕ} (law : IsPSet L) (pa : 4 ≤ a) (ea : a%2=0)
    (et : t%2=0) (base : ¬ Q L (3*a) (4*a) t)
    (em : m%2=0) (low : m*(3*a) ≤ t) (up : w < m*(3*a)+3*a)
    (ej : j%2=0) (l : j*(4*a)+4*a ≤ t) (h : w < j*(4*a)+7*a)
    (tw : t < w) (ow : w%2=1) :
    Q L (3*a) (4*a) w := by
  induction w using Nat.strong_induction_on with
  | h w ih =>
    refine bridgeStep law pa ea ow (by omega) em (by omega) up ej (by omega) h ?_
    by_cases first : w-1=t
    · rwa [first]
    exact down₃ law (by omega)
      (ih (w-1-1) (by omega) (by omega) (by omega) (by omega) (by omega))

/-- All odd offsets less than 2a. -/
theorem firstBridge (law : IsPSet L) (pa : 4 ≤ a) (ea : a%2=0)
    (oi : i%2=1) (ia : i < 2*a) :
    Q L (3*a) (4*a) ((8*n+5)*(3*a)-i) := by
  have base : ¬ Q L (3*a) (4*a) ((24*n+13)*a) := by
    apply dropMiddle law (by omega) (by omega)
    rw [show 4*a-3*a=a by omega,swap₁₂]
    exact thirdWide law (by omega) ea (by omega) (by omega) (by omega)
  have et := evenMul ea (24*n+13)
  have upper : (8*n+5)*(3*a)=(24*n+13)*a+2*a := by ring
  have low : (8*n+4)*(3*a)+a=(24*n+13)*a := by ring
  have prev : (6*n+2)*(4*a)+5*a=(24*n+13)*a := by ring
  refine strip (m:=8*n+4) (j:=6*n+2) law pa ea et base (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem firstGate (law : IsPSet L) (pa : 4 ≤ a) (ea : a%2=0)
    (pn : 0 < n) (oi : i%2=1) (ia : i < 2*a) :
    Q L (3*a) (3*(3*a)-1) ((8*n+5)*(3*a)-i) := by
  have eq : (8*n+5)*(3*a)=(6*n+2)*(4*a)+7*a := by ring
  have even := evenMul (x:=3*a) (by omega) (8*n+5)
  refine thirdGateAt (q:=4*a) law (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) oi (by omega) ?_ (firstBridge law pa ea oi ia)
  exact start (j:=6*n+2) law (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)


/-- A shifted even position between the two odd strips. -/
theorem betweenBridge (law : IsPSet L) (go : Seed L a h) :
    Q L (3*a) (4*a) ((8*n+6)*(3*a)-h) := by
  obtain ⟨pa,gap⟩ := go.space
  have ea := go.ex
  have eh := go.eh
  have eq : (8*n+6)*(3*a)=(6*n+4)*(4*a)+2*a := by ring
  have prev : (8*n+6)*(3*a)=(8*n+5)*(3*a)+3*a := by ring
  have big := Nat.mul_le_mul_right (3*a) (show 5 ≤ 8*n+5 by omega)
  have es := evenMul (x:=3*a) (by omega) (8*n+6)
  apply evenStep law (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact start (j:=6*n+4) law (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [show 4*a-3*a=a by omega,swap₁₂,
        show (8*n+6)*(3*a)=(24*n+18)*a by ring]
    exact seedEven law go (by omega) (by omega)
  · apply down₃ law (by omega)
    rw [show (8*n+6)*(3*a)-h-3*a-1=(8*n+5)*(3*a)-(h+1) by omega]
    exact firstBridge law pa ea (by omega) (by omega)
  · apply down₃ law (by omega)
    rw [show (8*n+6)*(3*a)-h-4*a-1=(8*n+5)*(3*a)-(a+h+1) by omega]
    exact firstBridge law pa ea (by omega) (by omega)

theorem secondBridge (law : IsPSet L) (go : Seed L a h)
    (oi : i%2=1) (ih : i < h) :
    Q L (3*a) (4*a) ((8*n+7)*(3*a)-i) := by
  obtain ⟨pa,gap⟩ := go.space
  have ea := go.ex
  have eh := go.eh
  have base : ¬ Q L (3*a) (4*a) ((8*n+7)*(3*a)-h) := by
    have eq : (8*n+7)*(3*a)=(8*n+6)*(3*a)+3*a := by ring
    have big := Nat.mul_le_mul_right (3*a) (show 6 ≤ 8*n+6 by omega)
    apply subtract₃ (t:=3*a) law (by simp) (by omega) (by omega)
    rw [show (8*n+7)*(3*a)-h-3*a=(8*n+6)*(3*a)-h by omega]
    exact betweenBridge law go
  have first : (8*n+7)*(3*a)=(8*n+6)*(3*a)+3*a := by ring
  have prev : (8*n+7)*(3*a)=(6*n+4)*(4*a)+5*a := by ring
  have even := evenMul (x:=3*a) (by omega) (8*n+7)
  refine strip (m:=8*n+6) (j:=6*n+4) law pa ea (by omega) base (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem secondGate (law : IsPSet L) (go : Seed L a h)
    (oi : i%2=1) (ih : i < h) :
    Q L (3*a) (3*(3*a)-1) ((8*n+7)*(3*a)-i) := by
  obtain ⟨pa,gap⟩ := go.space
  have ea := go.ex
  have eq : (8*n+7)*(3*a)=(6*n+4)*(4*a)+5*a := by ring
  have even := evenMul (x:=3*a) (by omega) (8*n+7)
  refine thirdGateAt (q:=4*a) law (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) oi (by omega) ?_ (secondBridge law go oi ih)
  exact start (j:=6*n+4) law (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)

#print axioms firstBridge
#print axioms firstGate
#print axioms betweenBridge
#print axioms secondBridge
#print axioms secondGate
end BCert.Chain
