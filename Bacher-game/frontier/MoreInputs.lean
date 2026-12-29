import More79
import More87
import More107
import More111
import PayCount

/-! Instantiate the four local alternatives with one arithmetic
witness. When a surface input falls outside the old coordinate
range, move the surface ten sites to the left. -/
namespace BCert.Row12.Neighbors.Six.Extra.More
open Counterflow Horizon Powers
variable {L : Set Pos} {k r a N x : ℕ}

private theorem rewind (L : Set Pos) (k : ℕ) (lo : 10≤a) (A t z : ℕ) :
    (read L k (a-10)).E A t (z+20) ↔ (read L k a).E A t z := by
  simp only [Counterflow.read,excerpt,col]
  rw [show (fastTime k-1-t)*(2*k)+2*(a-10+1)+(z+20)-24 =
      (fastTime k-1-t)*(2*k)+2*(a+1)+z-24 by omega]

set_option maxHeartbeats 2200000 in
theorem inputs79 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=79) (fit : r+20≤N) :
    More79.Input (read L k (r-12)) := by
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
  · intro v
    have := (g.row2 34 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

set_option maxHeartbeats 2200000 in
theorem inputs87 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=87) (fit : r+15≤N) :
    More87.Input (read L k (r-17)) := by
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
  · exact (g.row4 48 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 50 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 58 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (g.row8 22 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (g.row8 52 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row10 28 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

set_option maxHeartbeats 2200000 in
theorem inputs107 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=107) (fit : r+14≤N) :
    More107.Input (read L k (r-18)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-18) (by omega)
  have h := grid law tr cx shape (by omega : 35≤r-18-10) (by omega)
  constructor
  · exact (rewind L k (a:=r-18) (by omega) 0 0 18).mp ((h.row0 38 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 40 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-18) (by omega) 0 0 20).mpr v)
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
  · exact (g.row0 50 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 52 (by decide) (by decide) (by decide)).mp v
    omega
  · intro v
    have := (h.row2 34 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-18) (by omega) 2 0 14).mpr v)
    omega
  · exact (rewind L k (a:=r-18) (by omega) 2 0 18).mp ((h.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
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
  · exact (rewind L k (a:=r-18) (by omega) 4 0 10).mp ((h.row4 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (g.row4 16 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 28 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 20 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 28 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 44 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 24 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 44 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row10 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row10 38 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

set_option maxHeartbeats 2200000 in
theorem inputs111 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : r%120=111) (fit : r+17≤N) :
    More111.Input (read L k (r-15)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤r-15) (by omega)
  have h := grid law tr cx shape (by omega : 35≤r-15-10) (by omega)
  constructor
  · exact (rewind L k (a:=r-15) (by omega) 0 0 4).mp ((h.row0 24 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 26 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-15) (by omega) 0 0 6).mpr v)
    omega
  · exact (rewind L k (a:=r-15) (by omega) 0 0 8).mp ((h.row0 28 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 30 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-15) (by omega) 0 0 10).mpr v)
    omega
  · exact (rewind L k (a:=r-15) (by omega) 0 0 12).mp ((h.row0 32 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 34 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-15) (by omega) 0 0 14).mpr v)
    omega
  · exact (rewind L k (a:=r-15) (by omega) 0 0 16).mp ((h.row0 36 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 38 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=r-15) (by omega) 0 0 18).mpr v)
    omega
  · exact (rewind L k (a:=r-15) (by omega) 0 0 20).mp ((h.row0 40 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (g.row0 22 (by decide) (by decide) (by decide)).mp v
    omega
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
  · exact (rewind L k (a:=r-15) (by omega) 2 0 4).mp ((h.row2 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row2 28 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-15) (by omega) 2 0 8).mpr v)
    omega
  · exact (rewind L k (a:=r-15) (by omega) 2 0 12).mp ((h.row2 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row2 36 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-15) (by omega) 2 0 16).mpr v)
    omega
  · exact (g.row2 20 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 24 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 28 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 32 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 36 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 40 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 44 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 48 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (h.row4 22 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-15) (by omega) 4 0 2).mpr v)
    omega
  · exact (rewind L k (a:=r-15) (by omega) 4 0 8).mp ((h.row4 28 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row4 34 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-15) (by omega) 4 0 14).mpr v)
    omega
  · exact (g.row4 20 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 38 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (h.row6 26 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-15) (by omega) 6 3 6).mpr v)
    omega
  · exact (rewind L k (a:=r-15) (by omega) 6 3 14).mp ((h.row6 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (g.row6 22 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 38 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 54 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (h.row8 30 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=r-15) (by omega) 8 4 10).mpr v)
    omega
  · exact (g.row8 20 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 30 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (g.row8 50 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (rewind L k (a:=r-15) (by omega) 10 4 12).mp ((h.row10 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))

#print axioms inputs79
#print axioms inputs87
#print axioms inputs107
#print axioms inputs111
end BCert.Row12.Neighbors.Six.Extra.More
