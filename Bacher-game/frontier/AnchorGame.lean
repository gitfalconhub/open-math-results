import Anchor103
import ExtraCount

/-! A retained center between the two intervals with additional edges. -/
namespace BCert.Row12.Neighbors.Six.Extra
open Counterflow Horizon Powers
variable {L : Set Pos} {k r N x a : ℕ}

set_option maxHeartbeats 850000 in
theorem inputs103 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=103) (fit : r+20≤N) :
    Anchor103.Input (read L k (r-12)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-12) (by omega)
  constructor
  · exact (g.row0 38 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 40 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 42 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 44 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 46 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row2 34 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row2 42 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 36 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · intro u
    have := (g.row6 32 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · intro u
    have := (g.row8 40 (by decide) (by decide) (by decide) (by omega)).mp u
    omega

theorem anchor103 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=103) (fit : r+20≤N) :
    retained L k (r-2) := by
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=r-12) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  obtain ⟨l,b,c,d,e,f⟩ := Anchor103.localStep _ ok (inputs103 law tr cx shape md fit)
  intro t ht
  unfold isolated
  rw [show r-2=r-12+10 by omega,show r-12+10+1=r-12+11 by omega,
    show r-12+10+2=r-12+12 by omega]
  rcases lt_trichotomy t (k/3) with lt|eq|gt
  · rw [show t=k/3-1 by omega]
    exact ⟨fun v => l ((beforePrior L k (r-12) 10).mpr v),(beforePrior L k (r-12) 11).mp b,
      fun v => c ((beforePrior L k (r-12) 12).mpr v)⟩
  · subst t
    exact ⟨fun v => d ((prior L k (r-12) 10).mpr v),(prior L k (r-12) 11).mp e,
      fun v => f ((prior L k (r-12) 12).mpr v)⟩
  rw [future law (by omega) (by omega)]
  exact ⟨fun v => (by omega : ¬(r-12+10)%2=0) ((tr.below _ (by omega) (by omega)).mp v),
    (tr.below _ (by omega) (by omega)).mpr (by omega),
    fun v => (by omega : ¬(r-12+12)%2=0) ((tr.below _ (by omega) (by omega)).mp v)⟩

theorem Aligned.middle (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120≤N) (md : a%120=45) : retained L k (a+56) := by
  obtain ⟨x,shape,cx⟩ := h.center
  have anchor := anchor103 law h.tracks cx shape (by omega : (a+58)%120=103) (by omega)
  rwa [show a+58-2=a+56 by omega] at anchor

#print axioms inputs103
#print axioms anchor103
#print axioms Aligned.middle
end BCert.Row12.Neighbors.Six.Extra
