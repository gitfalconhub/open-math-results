import LeftSixProfile

/-!
A uniform version of the physical-coordinate argument in Left35Profile.
Write each surface entry as one marked final word coordinate. The
terminal signs come from the six-label arithmetic progression.
-/
namespace BCert.Row12.Neighbors.Six.Extra
open BCert.Counterflow BCert.Row12.Horizon BCert.Row12.Powers
variable {L : Set Pos} {k a N x : ℕ}

structure Grid (w : Surface) (k a : ℕ) : Prop where
  row0 (z : ℕ) : 22≤z → z≤64 → z%2=0 →
    (w.E 0 0 z ↔ (a+z/2-11)%2=1)
  row2 (z : ℕ) : 20≤z → z≤58 → z%2=0 → (a+z/2-10)%2=0 →
    (w.E 2 0 z ↔ (a+z/2-10)%4=0)
  row4 (z : ℕ) : 16≤z → z≤64 → z%2=0 → (k/3+a+z/2-9)%3=0 →
    (w.E 4 0 z ↔ ((k/3+a+z/2-9)/3)%2=0)
  row6 (z : ℕ) : 16≤z → z≤64 → z%2=0 → (a+z/2-15)%4=0 →
    (w.E 6 3 z ↔ ((a+z/2-15)/4)%2=0)
  row8 (z : ℕ) : 16≤z → z≤64 → z%2=0 → (2*(k/3)+a+z/2-19)%5=0 →
    (w.E 8 4 z ↔ ((2*(k/3)+a+z/2-19)/5)%2=1)
  row10 (z : ℕ) : 16≤z → z≤64 → z%2=0 → (k/3+a+z/2-17)%6=0 →
    (w.E 10 4 z ↔ ((k/3+a+z/2-17)/6)%2=0)

private theorem move {A t z K Q R b : ℕ} (row : 2*k = 2*K+A)
    (time : fastTime k-1-t+Q=b)
    (rem : (fastTime k-1-t)*A + 2*(a+1) + z = Q*(2*K) + 2*R + 24) :
    (read L k a).E A t z ↔ (Early.board L).E (2*K) (2*K*b+2*R) := by
  have colEq : col (fastTime k) (2*k) (a+1) t z = 2*K*b+2*R := by
    unfold col
    rw [row,Nat.mul_add,←time,Nat.mul_add (2*K) (fastTime k-1-t) Q,
      Nat.mul_comm (2*K) (fastTime k-1-t),
      Nat.mul_comm (2*K) Q]
    omega
  simp only [Counterflow.read,excerpt,colEq,show 2*k-A=2*K by omega]

private theorem evenRead (law : IsPSet L) (A t z K Q R : ℕ)
    (size : 8≤K) (row : 2*k=2*K+A) (time : fastTime k-1-t+Q=fastTime K)
    (rem : (fastTime k-1-t)*A + 2*(a+1) + z = Q*(2*K) + 2*R + 24) :
    (read L k a).E A t z ↔ Ends.atHeap L K R := by
  rw [move row time rem, ←fast_read law size]
  rfl

private theorem oddRead (law : IsPSet L) (A t z K Q R : ℕ)
    (size : 12≤K) (row : 2*k=2*K+A) (time : fastTime k-1-t+Q=fastTime K-1)
    (rem : (fastTime k-1-t)*A + 2*(a+1) + z = Q*(2*K) + 2*R + 24) :
    (read L k a).E A t z ↔ ¬Ends.atHeap L K R := by
  rw [move row time rem, ←fast_read law (by omega)]
  unfold Advance.Fast.endRead
  rw [(zone law size).final]
  simp only [Advance.Fast.site,not_not]

set_option maxHeartbeats 1500000 in
theorem grid (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (lo : 35≤a) (fit : a+32≤N) :
    Grid (read L k a) k a := by
  have big := cx.big
  have hk : 12≤k := by omega
  have rules := Counterflow.rules (temperature law) (strip (a:=a) (by omega : k%3≠0)
    (by omega) (by unfold width fastTime;omega))
  constructor
  · intro z zl zh even
    let j := z/2-11
    have h := (tr.below (a+j) (by unfold j;omega) (by unfold j;omega)).symm.trans
      (FixedPair.terminalOff law hk a j)
    rw [show 22+2*j=z by unfold j;omega] at h
    rw [show a+z/2-11=a+j by unfold j;omega]
    constructor
    · intro u
      have odd : ¬(a+j)%2=0 := fun v => h.mp v u
      omega
    intro odd
    by_contra no
    have := h.mpr no
    omega
  · intro z zl zh even pos
    let j := z/2-10
    have h := (upper_read (a:=a) (j:=j) law hk (by omega) (by unfold j;omega)).trans
      (tr.top _ (by unfold j;omega) (by unfold j;omega) (by unfold j;omega))
    rw [show 20+2*j=z by unfold j;omega] at h
    have on : (light 2 0 z && day 2 0==1) = true := by
      have all : ∀ u : Fin 59, u.val%2=0 → 20≤u.val →
          (light 2 0 u.val && day 2 0==1) = true := by decide
      exact all ⟨z,by omega⟩ even zl
    constructor
    · intro e
      have miss : ¬(a+j)%4=2 := fun hz => rules.invH 2 0 z 1 on e (h.mpr hz)
      unfold j at miss
      omega
    intro bit
    by_contra no
    exact rules.invH 2 0 z 0 on (fun v => by have := h.mp v;unfold j at this;omega) no
  · intro z zl zh even pos
    have h := Center.force law cx (by unfold label;decide : label 3 20) (by decide)
      cx.third ((k/3+a+z/2-9)/3) 1 (a+z/2-9)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 3*ix 20 x=k-2 by unfold ix;omega,
      show 3*((k/3+a+z/2-9)/3)=(k/3+a+z/2-9) by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    rw [evenRead law 4 0 z (k-2) 1 (k/3+a+z/2-9) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact h
  · intro z zl zh even pos
    have h := Center.force law cx (by unfold label;decide : label 4 15) (by decide)
      cx.fourth ((a+z/2-15)/4) 0 (3*((a+z/2-15)/4))
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 4*ix 15 x=k-3 by unfold ix;omega,
      show 4*((a+z/2-15)/4)=(a+z/2-15) by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    rw [evenRead law 6 3 z (k-3) 2 (a+z/2-15) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact h
  · intro z zl zh even pos
    have h := Center.force law cx (by unfold label;decide : label 5 12) (by decide)
      cx.fifth ((2*(k/3)+a+z/2-19)/5) 2 ((3*(a+z/2)-53)/5)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 5*ix 12 x=k-4 by unfold ix;omega,
      show 5*((2*(k/3)+a+z/2-19)/5)=(2*(k/3)+a+z/2-19) by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    rw [oddRead law 8 4 z (k-4) 2 (2*(k/3)+a+z/2-19) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    have test : Ends.atHeap L (k-4) (2*(k/3)+a+z/2-19) ↔
        ((2*(k/3)+a+z/2-19)/5)%2=0 := h
    rw [test]
    omega
  · intro z zl zh even pos
    have h := Center.force law cx (by unfold label;decide : label 6 10) (by decide)
      cx.sixth ((k/3+a+z/2-17)/6) 1 ((a+z/2-16)/2)
      (by omega) (by omega) (by unfold ix;omega) (by unfold ix;omega)
    rw [show 6*ix 10 x=k-5 by unfold ix;omega,
      show 6*((k/3+a+z/2-17)/6)=(k/3+a+z/2-17) by omega] at h
    rw [←Early.fast_probe law (by omega) (by omega)] at h
    rw [evenRead law 10 4 z (k-5) 3 (k/3+a+z/2-17) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact h

#print axioms grid
end BCert.Row12.Neighbors.Six.Extra
