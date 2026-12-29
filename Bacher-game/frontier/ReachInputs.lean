import Reach143
import Reach135
import Reach139
import MoreCount

/-! Instantiate the three local alternatives with one arithmetic
witness. When a surface input falls outside the old coordinate
range, move the surface ten sites to the left. -/
namespace BCert.Row12.Neighbors.Six.Extra.Reach
open Counterflow Horizon Powers
variable {L : Set Pos} {k r a N x : ℕ}

private theorem rewind (L : Set Pos) (k : ℕ) (lo : 10≤a) (A t z : ℕ) :
    (read L k (a-10)).E A t (z+20) ↔ (read L k a).E A t z := by
  simp only [Counterflow.read,excerpt,col]
  rw [show (fastTime k-1-t)*(2*k)+2*(a-10+1)+(z+20)-24 =
      (fastTime k-1-t)*(2*k)+2*(a+1)+z-24 by omega]

set_option maxHeartbeats 2200000 in
theorem inputs143 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (lo : 143≤r)
    (md : r%120=23) (fit : r+20≤N) :
    Reach143.Input (read L k (r-12)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-12) (by omega)
  constructor
  · exact (g.row0 38 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 40 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 42 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 44 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row2 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 34 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (g.row4 28 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 32 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (g.row8 40 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

set_option maxHeartbeats 2200000 in
theorem inputs135 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (lo : 147≤r)
    (md : r%120=27) (fit : r+15≤N) :
    Reach135.Input (read L k (r-17)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-17) (by omega)
  have h := grid law tr cx shape (by omega : 35≤r-17-10) (by omega)
  constructor
  · exact (g.row0 24 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 26 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 28 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 30 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 32 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 34 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 36 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 38 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 40 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 42 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 44 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 46 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 48 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 50 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 52 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 54 (by decide) (by decide) (by decide)).mp v
    omega
  · intro v
    have := (g.row2 20 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 28 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 44 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 48 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 52 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (rewind L k (a:=r-17) (by omega) 4 0 12).mp ((h.row4 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (g.row4 18 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 30 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 36 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (g.row6 18 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 34 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 42 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 50 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 58 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 22 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 52 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row10 28 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row10 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)

set_option maxHeartbeats 2200000 in
theorem inputs139 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (lo : 147≤r)
    (md : r%120=27) (fit : r+18≤N) :
    Reach139.Input (read L k (r-14)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-14) (by omega)
  have h := grid law tr cx shape (by omega : 35≤r-14-10) (by omega)
  constructor
  · exact (rewind L k (a:=r-14) (by omega) 0 0 10).mp ((h.row0 30 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 32 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-14) (by omega) 0 0 12).mpr v)
    omega
  · exact (rewind L k (a:=r-14) (by omega) 0 0 14).mp ((h.row0 34 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 36 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-14) (by omega) 0 0 16).mpr v)
    omega
  · exact (rewind L k (a:=r-14) (by omega) 0 0 18).mp ((h.row0 38 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 40 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-14) (by omega) 0 0 20).mpr v)
    omega
  · exact (g.row0 22 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 24 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 26 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 28 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 30 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 32 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 34 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 36 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 38 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 40 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 42 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 44 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 46 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 48 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 50 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 52 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 54 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 56 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 58 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 60 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (rewind L k (a:=r-14) (by omega) 2 0 10).mp ((h.row2 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row2 34 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-14) (by omega) 2 0 14).mpr v)
    omega
  · exact (rewind L k (a:=r-14) (by omega) 2 0 18).mp ((h.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (g.row2 22 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 30 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 38 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 42 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 46 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 50 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 54 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 58 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (rewind L k (a:=r-14) (by omega) 4 0 6).mp ((h.row4 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row4 32 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-14) (by omega) 4 0 12).mpr v)
    omega
  · exact (g.row4 18 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 24 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 42 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 48 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (h.row6 32 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-14) (by omega) 6 3 12).mpr v)
    omega
  · exact (g.row6 20 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 28 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 36 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 44 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 52 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 60 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (g.row8 16 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 56 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row10 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row10 46 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

#print axioms inputs143
#print axioms inputs135
#print axioms inputs139
end BCert.Row12.Neighbors.Six.Extra.Reach
