import Pay43
import Pay55
import AnchorCount

/-!
Instantiate both local rule certificates. Three leftmost inputs
at residue 43 come from the preceding surface at residue 26.
-/
namespace BCert.Row12.Neighbors.Six.Extra.Pay
open Counterflow Horizon Powers
variable {L : Set Pos} {k r N x : ℕ}

private theorem rewind (L : Set Pos) (k : ℕ) (lo : 43≤r) (A t z : ℕ) :
    (read L k (r-17)).E A t (z+18) ↔ (read L k (r-8)).E A t z := by
  simp only [Counterflow.read,excerpt,col]
  rw [show (fastTime k-1-t)*(2*k)+2*(r-17+1)+(z+18)-24 =
      (fastTime k-1-t)*(2*k)+2*(r-8+1)+z-24 by omega]

set_option maxHeartbeats 2500000 in
theorem inputs43 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=43) (fit : r+24≤N) :
    Pay43.Input (read L k (r-8)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-8) (by omega)
  have big := tr.high
  have p := cx.profile law (by omega : r-17+9≤N) (by omega)
  rw [←shape] at p
  have i := FixedPair.given law tr (by omega : 17≤r-17) (by omega) (by omega)
    (p.deep law (by omega) tr.side (by omega))
  constructor
  · exact (g.row0 22 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 24 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 26 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 28 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 30 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 32 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 34 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 36 (by decide) (by decide) (by decide)).mp u
    omega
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
    have := (g.row0 48 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 50 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 52 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 54 (by decide) (by decide) (by decide)).mpr (by omega)
  · exact (rewind L k (r:=r) (by omega) 2 0 14).mp i.m12
  · exact fun v => i.m13 ((rewind L k (r:=r) (by omega) 2 0 18).mpr v)
  · exact (g.row2 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row2 26 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row2 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row2 34 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row2 42 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row2 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row2 50 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (rewind L k (r:=r) (by omega) 4 0 10).mp i.m15
  · intro u
    have := (g.row4 16 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 28 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 40 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 16 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 32 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 56 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (g.row8 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row8 32 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row8 42 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row8 52 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · intro u
    have := (g.row10 26 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row10 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)

set_option maxHeartbeats 2500000 in
theorem inputs55 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=55) (fit : r+20≤N) :
    Pay55.Input (read L k (r-12)) := by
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
    have := (g.row8 36 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row8 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)

abbrev u (L : Set Pos) (k : ℕ) := Travel.sample L k (k/3-1)

theorem bundle (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=43) (fit : r+24≤N) :
    (u L k (r-5) ∧ u L k (r-1)) ∨ u L k (r+1) ∨ u L k (r+5) ∨ u L k (r+7) := by
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=r-8) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have h := Pay43.localStep _ ok (inputs43 law tr cx shape md fit)
  rw [show r-5=r-8+3 by omega,show r-1=r-8+7 by omega,show r+1=r-8+9 by omega,
    show r+5=r-8+13 by omega,show r+7=r-8+15 by omega]
  rcases h with ⟨a,b⟩|c|d|e
  · exact .inl ⟨(beforePrior L k (r-8) 3).mp a,(beforePrior L k (r-8) 7).mp b⟩
  · exact .inr (.inl ((beforePrior L k (r-8) 9).mp c))
  · exact .inr (.inr (.inl ((beforePrior L k (r-8) 13).mp d)))
  exact .inr (.inr (.inr ((beforePrior L k (r-8) 15).mp e)))

theorem single (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=55) (fit : r+20≤N) :
    u L k (r-1) := by
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=r-12) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have h := Pay55.localStep _ ok (inputs55 law tr cx shape md fit)
  rw [show r-1=r-12+11 by omega]
  exact (beforePrior L k (r-12) 11).mp h

#print axioms bundle
#print axioms single
end BCert.Row12.Neighbors.Six.Extra.Pay
