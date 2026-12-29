import PackEighteen
import PackRules
import FastGuard

/-! Connect the local start test to the game. The paid edge is
indexed by its left endpoint r, so the first new one is at r+1. -/
namespace BCert.Counterflow
open Classical BCert.Window BCert.Window.Runs
open BCert.Row12 BCert.Row12.Powers BCert.Row12.Horizon
noncomputable section
variable {L : Set Pos} {k a e r j : ℕ}

def fee (L : Set Pos) (k e : ℕ) := novelRise (earlyLower L k) (Ends.atHeap L k) e

theorem temperature (law : IsPSet L) : Temperature (Early.board L) :=
  ⟨Early.laws law,fun _ _ => Faster.odd law,fun _ _ => Faster.even law,
    fun _ _ => Faster.clear law⟩

theorem strip (dv : k%3 ≠ 0) (lo : 17 ≤ a) (hi : a+19 ≤ width k) :
    Interior (fastTime k) (2*k) (a+1) := by
  unfold width fastTime at hi
  unfold fastTime
  constructor <;> omega

def read (L : Set Pos) (k a : ℕ) := excerpt (Early.board L) (fastTime k) (2*k) (a+1)

theorem see (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a) (fit : a+j<k) :
    (read L k a).D 1 0 (20+2*j) ↔ earlyFill L k (a+j) := by
  have win := (zone law hk).tile (by omega : 1 ≤ a+j) (by omega)
  rw [show earlyFill L k (a+j) ↔ (Early.board L).D (2*k-1)
      (Advance.Fast.site (2*k) (fastTime k) (a+j)-2) from win.detect (Early.laws law)]
  simp only [read,excerpt,col,Advance.Fast.site,Nat.sub_zero]
  rw [Nat.mul_comm (fastTime k - 1)]
  rw [show 2*k*(fastTime k-1)+2*(a+1)+(20+2*j)-24 =
    2*k*(fastTime k-1)+2*(a+j)-2 by omega]

theorem prior (L : Set Pos) (k a j : ℕ) :
    (read L k a).E 0 1 (22+2*j) ↔ earlyLower L k (a+j) := by
  unfold earlyLower
  rw [←old_read]
  simp only [read,excerpt,col,Advance.Fast.endRead,Nat.sub_zero]
  rw [show fastTime k-1-1=fastTime k-2 by omega,Nat.mul_comm (fastTime k-2)]
  rw [show 2*k*(fastTime k-2)+2*(a+1)+(22+2*j)-24 =
    2*k*(fastTime k-2)+2*(a+j) by omega]

theorem paidStep (law : IsPSet L) (hk : 12 ≤ k) (ha : 1 ≤ a)
    (bound : a+j+3 ≤ e) (fit : e < k) (yes : 0 < fee L k e (a+j)) :
    paid (read L k a) j := by
  have paidEdge : ¬Ends.atHeap L k (a+j) ∧ Ends.atHeap L k (a+j+1) ∧
      ¬touches (earlyLower L k) (Ends.atHeap L k) e (a+j+1) := by
    unfold fee novelRise bit at yes
    split at yes
    · assumption
    omega
  have ⟨off,on,fresh⟩ := paidEdge
  rw [touchStep (by omega : a+j+1 ≤ e)] at fresh
  have one : ¬earlyLower L k (a+j+1) := fun p => fresh (.inl p)
  have no := fun q => fresh (.inr ⟨on,(touchStep (by omega : a+j+2 ≤ e)).mpr q⟩)
  have two : ¬earlyLower L k (a+j+2) := fun p => no (.inl p)
  have new := (earlyStart law hk (by omega) (by omega) off on one).1
  have left := fun t => off ((earlyUpdate law hk (by omega) (by omega)).mpr t)
  unfold paid
  rw [see law hk ha (by omega : a+j<k),prior,
    show 22+2*j=20+2*(j+1) by omega,
    show 24+2*j=20+2*(j+2) by omega,
    see law hk ha (by omega : a+(j+1)<k),see law hk ha (by omega : a+(j+2)<k),
    show 20+2*(j+2)=22+2*(j+1) by omega,show 26+2*j=22+2*(j+2) by omega,
    show 28+2*j=22+2*(j+3) by omega,prior,prior,prior]
  refine ⟨fun t => left (.inr (.inl t)),new,fun t => left (.inl t),one,two,?_⟩
  intro plus old
  refine no (.inr ⟨(earlyUpdate law hk (by omega) (by omega)).mpr (.inr (.inl plus)),?_⟩)
  exact (touchStep (by omega : a+j+3 ≤ e)).mpr (.inl old)

end
end BCert.Counterflow
open BCert.Counterflow
#print axioms temperature
#print axioms strip
#print axioms see
#print axioms prior
#print axioms paidStep
