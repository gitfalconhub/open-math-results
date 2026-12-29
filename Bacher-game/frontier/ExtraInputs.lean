import Extra47
import Extra75
import Extra115
import ExtraSurface

/-! Instantiate the three local alternatives with the common marker grid. -/
namespace BCert.Row12.Neighbors.Six.Extra
open Counterflow
variable {L : Set Pos} {k r N x : ℕ}

set_option maxHeartbeats 1200000 in
theorem inputs47 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=47) (fit : r+20≤N) :
    Extra47.Input (read L k (r-12)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-12) (by omega)
  constructor
  · exact (g.row0 38 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 40 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 42 (by decide) (by decide) (by decide)).mpr (by omega)
  · exact (g.row0 46 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row2 34 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row2 42 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · intro u
    have := (g.row4 28 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 40 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row8 42 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)

set_option maxHeartbeats 1200000 in
theorem inputs75 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=75) (fit : r+20≤N) :
    Extra75.Input (read L k (r-12)) := by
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
    have := (g.row0 48 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 50 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 52 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 54 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 56 (by decide) (by decide) (by decide)).mp u
    omega
  · exact (g.row0 58 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro u
    have := (g.row0 60 (by decide) (by decide) (by decide)).mp u
    omega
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
  · exact (g.row2 54 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row2 58 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 32 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 44 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 50 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 56 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 64 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row8 36 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row8 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row8 56 (by decide) (by decide) (by decide) (by omega)).mp u
    omega

set_option maxHeartbeats 1200000 in
theorem inputs115 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=115) (fit : r+20≤N) :
    Extra115.Input (read L k (r-12)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-12) (by omega)
  constructor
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
  · intro u
    have := (g.row0 56 (by decide) (by decide) (by decide)).mp u
    omega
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
  · exact (g.row2 54 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (g.row4 18 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 24 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row4 36 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row4 42 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (g.row6 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro u
    have := (g.row6 56 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · intro u
    have := (g.row8 36 (by decide) (by decide) (by decide) (by omega)).mp u
    omega
  · exact (g.row8 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (g.row10 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)

#print axioms inputs47
#print axioms inputs75
#print axioms inputs115
end BCert.Row12.Neighbors.Six.Extra
