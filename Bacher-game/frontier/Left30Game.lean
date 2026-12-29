import Left30Packed
import Left35Profile

/-!
Translate the western proof four sites back in the same surface.
Only one further ordinary entry on row k-2 is needed.
-/
namespace BCert.Counterflow.WestPair
open BCert.Row12 BCert.Row12.Horizon BCert.Row12.Powers BCert.Row12.Neighbors
variable {L : Set Pos} {k a N : ℕ}

theorem shift (L : Set Pos) (k : ℕ) (ha : 4≤a) (A t z : ℕ) :
    (read L k (a-4)).E A t (z+8) ↔ (read L k a).E A t z := by
  simp only [read,excerpt,col]
  rw [show (fastTime k-1-t)*(2*k)+2*(a-4+1)+(z+8)-24 =
      (fastTime k-1-t)*(2*k)+2*(a+1)+z-24 by omega]

theorem extra (law : IsPSet L) (hk : 12≤k) (side : k%3=2) (ha : 4≤a)
    (west : Ends.atHeap L (k-2) (k/3+a-1)) : (read L k (a-4)).E 4 0 24 := by
  have time : fastTime k-1+1=fastTime (k-2) := by unfold fastTime;omega
  have eq : col (fastTime k) (2*k) (a-4+1) 0 24 =
      2*(k-2)*fastTime (k-2)+2*(k/3+a-1) := by
    unfold col
    rw [Nat.sub_zero,show 2*k=2*(k-2)+4 by omega,Nat.mul_add,←time,
      Nat.mul_add (2*(k-2)) (fastTime k-1) 1,Nat.mul_comm (2*(k-2)) (fastTime k-1)]
    unfold fastTime
    omega
  simp only [read,excerpt,eq,show 2*k-4=2*(k-2) by omega]
  rw [←fast_read law (by omega)] at west
  exact west

theorem given (law : IsPSet L) (tr : Tracks L k N) (lo : 26≤a)
    (fit : a+9≤N) (md : a%4=2) (p : FixedPair.Profile L k a)
    (west : Ends.atHeap L (k-2) (k/3+a-1)) :
    Input (read L k (a-4)) := by
  have big := tr.high
  have h := FixedPair.given law tr (by omega) fit md
    (p.deep law (by omega) tr.side (by omega))
  have forward := shift L k (by omega : 4≤a)
  exact ⟨(forward 0 0 24).mpr h.m0,fun v => h.m1 ((forward 0 0 26).mp v),
    (forward 0 0 28).mpr h.m2,fun v => h.m3 ((forward 0 0 30).mp v),
    (forward 0 0 32).mpr h.m4,fun v => h.m9 ((forward 2 0 20).mp v),
    (forward 2 0 24).mpr h.m10,fun v => h.m11 ((forward 2 0 28).mp v),
    extra law (by omega) tr.side (by omega) west,
    fun v => h.m14 ((forward 4 0 22).mp v),(forward 6 3 26).mpr h.m17,
    fun v => h.m18 ((forward 6 3 34).mp v),fun v => h.m20 ((forward 8 4 30).mp v)⟩

theorem game (law : IsPSet L) (tr : Tracks L k N) (lo : 26≤a)
    (fit : a+9≤N) (md : a%4=2) (p : FixedPair.Profile L k a)
    (west : Ends.atHeap L (k-2) (k/3+a-1)) :
    retained L k (a+3) := by
  have big := tr.high
  have side := tr.side
  have hi : a-4+19≤width k := by unfold width fastTime;omega
  have ok := rules (temperature law) (strip (by omega : k%3≠0) (by omega) hi)
  obtain ⟨l,b,c,d,e,f⟩ := localStep _ ok (given law tr lo fit md p west)
  intro t ht
  unfold isolated
  rw [show a+3=a-4+7 by omega,show a-4+7+1=a-4+8 by omega,
    show a-4+7+2=a-4+9 by omega]
  rcases lt_trichotomy t (k/3) with lt|eq|gt
  · rw [show t=k/3-1 by omega]
    exact ⟨fun v => l ((beforePrior L k (a-4) 7).mpr v),(beforePrior L k (a-4) 8).mp b,
      fun v => c ((beforePrior L k (a-4) 9).mpr v)⟩
  · subst t
    exact ⟨fun v => d ((prior L k (a-4) 7).mpr v),(prior L k (a-4) 8).mp e,
      fun v => f ((prior L k (a-4) 9).mpr v)⟩
  rw [future law (by omega) (by omega)]
  exact ⟨fun v => (by omega : ¬(a-4+7)%2=0) ((tr.below _ (by omega) (by omega)).mp v),
    (tr.below _ (by omega) (by omega)).mpr (by omega),
    fun v => (by omega : ¬(a-4+9)%2=0) ((tr.below _ (by omega) (by omega)).mp v)⟩

#print axioms shift
#print axioms extra
#print axioms given
#print axioms game
end BCert.Counterflow.WestPair
