import RowEarlier
import RowInterrupt
import DropBalance

/-! The earlier period shortens both the sample and the exact accounting
    of surviving drops in the same ordinary (non-cyclic) word. -/
namespace BCert.Row12.Early
open Interrupt Progression
open UnitRows.Variation
open Finset
variable {L : Set Pos} {k r t a : ℕ}

/-- Number of pairs of quotient blocks needed to read the probe. -/
def horizon (k : ℕ) := (k+2)/3+1

theorem count_eq (hk : 5 ≤ k) : Advance.count (2*k-1) = 2*horizon k := by
  unfold Advance.count horizon
  omega

theorem ready (law : IsPSet L) (hk : 5 ≤ k)
    (ht : (2*k-1)*(2*horizon k) ≤ t) : Phase L (2*k-1) t := by
  rw [← count_eq hk] at ht
  exact odd law (by omega) (by omega) ht

theorem unblocked (law : IsPSet L) (hk : 5 ≤ k)
    (late : (2*k-1)*(2*horizon k) < col (2*k) r t) :
    ¬Interrupt.Block L (2*k) r t := by
  have ev : col (2*k) r t%2=0 := by unfold col;rw [Nat.mul_assoc,← Nat.mul_add];omega
  have a := ready law hk (Nat.le_of_lt late)
  have b := ready law hk (by omega : (2*k-1)*(2*horizon k) ≤ col (2*k) r t-1)
  rw [Phase,if_pos (by omega)] at a b
  have g := Advance.enough (by omega : 9 ≤ 2*k-1)
  rw [count_eq hk] at g
  have x : 2*(2*k)<col (2*k) r t-1 := by omega
  have y : (col (2*k) r t-1)%2=1 := by omega
  rintro (e|e|h)
  · have := a.1.mp e
    omega
  · exact ((stepE law (by omega) x).mp e).1 (b.1.mpr y)
  · exact ((stepH law (by omega) x).mp h).2.1 (b.2.1.mpr y)

theorem last_time (law : IsPSet L) (hk : 5 ≤ k)
    (s : Stamp L (2*k) r (2*k+2) a) :
    a < 2*horizon k ∧ (2 ≤ a → col (2*k) r a ≤ (2*k-1)*(2*horizon k)) := by
  have b : 2 ≤ a → col (2*k) r a ≤ (2*k-1)*(2*horizon k) := by
    intro g
    by_contra h
    exact unblocked law hk (by omega) (s.cause g)
  refine ⟨?_,b⟩
  have lo : 1 ≤ horizon k := by unfold horizon;omega
  by_contra h
  have g := b (by omega)
  unfold col at g
  rw [Nat.sub_mul,Nat.one_mul] at g
  have w := Nat.mul_le_mul_left (2*k) (show 2*horizon k ≤ a by omega)
  have u := Nat.mul_le_mul_right (2*horizon k) (show 1 ≤ 2*k by omega)
  omega

theorem quick (law : IsPSet L) (hk : 5 ≤ k) (hr : 1 ≤ r) :
    Travel.sample L k (horizon k) r ↔ Probe L 1 k r := by
  obtain ⟨a,h⟩ := stamp law (by omega : 2 ≤ 2*k) hr (by omega : 1 ≤ 2*k+2)
  have limit := (last_time law hk h).1
  have bound : horizon k ≤ k+1 := by unfold horizon;omega
  have e := h.read (2*horizon k) (by omega) (by omega) (by omega)
  rw [show (2*horizon k+a)%2=a%2 by omega] at e
  exact e.trans (probe h).symm

theorem fast_probe (law : IsPSet L) (hk : 5 ≤ k) (hr : 1 ≤ r) :
    P L (4*k) (4*(2*k*horizon k+r)) ↔ Probe L 1 k r := by
  rw [← quick law hk hr,Travel.sample,E,Travel.slot]
  rw [show 2*(2*k)=4*k by ring,show 2*(2*k*(2*horizon k)+2*r)=4*(2*k*horizon k+r) by ring]

theorem earlyFalls (law : IsPSet L) (hk : 5 ≤ k) :
    Travel.falls L k (horizon k) = Travel.falls L k (k+1) := by
  ext s
  rw [Travel.mem_falls,Travel.mem_falls]
  by_cases lo : 2 ≤ s
  · rw [quick law hk (by omega : 1 ≤ s-1),quick law hk (by omega : 1 ≤ s),
        Travel.sample_final,Travel.sample_final]
  simp [lo]

theorem shorterBalance (law : IsPSet L) (hk : 5 ≤ k) :
    actual L k + Travel.one (Probe L 1 k 1) +
      2*(∑ t ∈ range ((k+2)/3), (Travel.lost L k (t+1)).card) =
    2*(Travel.falls L k 1).card +
      2*(∑ t ∈ range ((k+2)/3), (Travel.fresh L k (t+1)).card) +
      Travel.one (Probe L 1 k (k-1)) := by
  have a := Travel.account (L:=L) (k:=k) (n:=(k+2)/3)
  have h := earlyFalls law hk
  unfold horizon at h
  rw [h] at a
  have b := Travel.terminal (L:=L) (by omega : 2 ≤ k)
  omega

#print axioms last_time
#print axioms fast_probe
#print axioms shorterBalance
end BCert.Row12.Early
