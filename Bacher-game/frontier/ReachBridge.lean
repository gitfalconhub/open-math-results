import ReachRead

/-!
Across the boundary, 24 edges cost at least ten changes.
All four-edge counts start and end at prescribed zeros.
-/
namespace BCert.Row12.Neighbors.Six.Extra.Reach
open Window More
variable {L : Set Pos} {k a N t : ℕ}

private theorem eight (L : Set Pos) (k a t : ℕ) :
    changes (Travel.sample L k t) a 8 = cost L k t a + cost L k t (a+4) := by
  unfold More.cost changes
  exact splitCost (by decide : 4≤8)

private theorem sum (L : Set Pos) (k a t : ℕ) :
    changes (Travel.sample L k t) a 24 =
    cost L k t a + cost L k t (a+4) + (cost L k t (a+8) + cost L k t (a+12)) +
      (cost L k t (a+16) + cost L k t (a+20)) := by
  unfold More.cost changes
  rw [splitCost (by decide : 16≤24),splitCost (by decide : 8≤16)]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add (eight L k a t) (eight L k (a+8) t))
    (eight L k (a+16) t)

theorem cross (h : Aligned L k N) (law : IsPSet L)
    (fit : a+34≤N) (lo : 131≤a) (md : a%120=11) (ht : k/3-1≤t) :
    10≤changes (Travel.sample L k t) a 24 := by
  have tr := h.tracks
  have twins := (h.twin law).passage (by omega : a+24≤N) (by omega)
  rw [show a+24-6=a+18 by omega,show a+24-2=a+22 by omega] at twins
  have end₁ : 2≤cost L k t (a+16) :=
    Pay.slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) (twins.1 t ht).2.1
  have end₂ : 2≤cost L k t (a+20) :=
    Pay.slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) (twins.2.1 t ht).2.1
  have start := Pay.two tr law (by omega : 19≤a) (by omega) (by omega) ht
  rw [eight] at start
  have A := face h law fit lo md ht
  have B := one h law fit lo md ht
  have C := second h law fit lo md ht twins.2.1
  rw [sum]
  omega

#print axioms cross
end BCert.Row12.Neighbors.Six.Extra.Reach
