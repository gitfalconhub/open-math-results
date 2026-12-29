import Left35Game

/-!
The nine deeper inputs can be stated entirely as entries of four
ordinary final words. Here q = k/3 and a+9 is the right-hand site.
-/
namespace BCert.Counterflow.FixedPair
open BCert.Row12 BCert.Row12.Horizon BCert.Row12.Powers BCert.Row12.Neighbors
variable {L : Set Pos} {k a N : ℕ}

structure Profile (L : Set Pos) (k a : ℕ) : Prop where
  p14 : ¬Ends.atHeap L (k-2) (k/3+a+2)
  p15 : Ends.atHeap L (k-2) (k/3+a+5)
  p16 : ¬Ends.atHeap L (k-2) (k/3+a+8)
  p17 : Ends.atHeap L (k-3) (a-2)
  p18 : ¬Ends.atHeap L (k-3) (a+2)
  p19 : Ends.atHeap L (k-3) (a+6)
  p20 : Ends.atHeap L (k-4) (2*(k/3)+a-4)
  p21 : ¬Ends.atHeap L (k-4) (2*(k/3)+a+1)
  p22 : Ends.atHeap L (k-5) (k/3+a-1)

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
  simp only [read,excerpt,colEq,show 2*k-A=2*K by omega]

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

theorem Profile.deep (law : IsPSet L) (hk : 17≤k) (side : k%3=2) (lo : 17≤a)
    (p : Profile L k a) : Deep (read L k a) := by
  constructor
  · rw [evenRead law 4 0 22 (k-2) 1 (k/3+a+2) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p14
  · rw [evenRead law 4 0 28 (k-2) 1 (k/3+a+5) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p15
  · rw [evenRead law 4 0 34 (k-2) 1 (k/3+a+8) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p16
  · rw [evenRead law 6 3 26 (k-3) 2 (a-2) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p17
  · rw [evenRead law 6 3 34 (k-3) 2 (a+2) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p18
  · rw [evenRead law 6 3 42 (k-3) 2 (a+6) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p19
  · rw [oddRead law 8 4 30 (k-4) 2 (2*(k/3)+a-4) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega),not_not]
    exact p.p20
  · rw [oddRead law 8 4 40 (k-4) 2 (2*(k/3)+a+1) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p21
  · rw [evenRead law 10 4 32 (k-5) 3 (k/3+a-1) (by omega) (by omega)
      (by unfold fastTime;omega) (by unfold fastTime;omega)]
    exact p.p22

theorem ordinary (law : IsPSet L) (tr : Tracks L k N) (lo : 17≤a)
    (fit : a+9≤N) (md : a%4=2) (p : Profile L k a) :
    retained L k (a+7) ∧
      (Travel.sample L k (k/3-2) (a+9) → ¬Travel.sample L k (k/3-2) (a+10)) := by
  have h := game law tr lo fit md (p.deep law (by have := tr.high;omega) tr.side lo)
  exact ⟨h.1,h.2.2⟩

#print axioms Profile.deep
#print axioms ordinary
end BCert.Counterflow.FixedPair
