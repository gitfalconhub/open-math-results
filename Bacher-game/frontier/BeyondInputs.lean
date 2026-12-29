import Beyond63
import Beyond67
import Beyond71
import Beyond75
import Beyond91
import ReachTest

/-! Use the original six arithmetic labels with an extra earlier time slice. -/
namespace BCert.Row12.Neighbors.Six.Extra.Beyond
open Counterflow Horizon Powers
variable {L : Set Pos} {k a N x : ℕ}

private theorem rewind (L : Set Pos) (k : ℕ) (lo : 10≤a) (A t z : ℕ) :
    (read L k (a-10)).E A t (z+20) ↔ (read L k a).E A t z := by
  simp only [Counterflow.read,excerpt,col]
  rw [show (fastTime k-1-t)*(2*k)+2*(a-10+1)+(z+20)-24 =
      (fastTime k-1-t)*(2*k)+2*(a+1)+z-24 by omega]

set_option maxHeartbeats 3200000 in
theorem inputs63 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : a%120=51) (fit : a+60≤N) :
    Beyond63.Input (read L k (a+0)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤a+0) (by omega)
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
  · exact (g.row4 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 32 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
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

set_option maxHeartbeats 3200000 in
theorem inputs67 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : a%120=51) (fit : a+60≤N) :
    Beyond67.Input (read L k (a+3)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤a+3) (by omega)
  have h := grid law tr cx shape (by omega : 35≤a+3-10) (by omega)
  constructor
  · exact (rewind L k (a:=a+3) (by omega) 0 0 16).mp ((h.row0 36 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 38 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=a+3) (by omega) 0 0 18).mpr v)
    omega
  · exact (rewind L k (a:=a+3) (by omega) 0 0 20).mp ((h.row0 40 (by decide) (by decide) (by decide)).mpr (by omega))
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
  · exact (rewind L k (a:=a+3) (by omega) 2 0 16).mp ((h.row2 36 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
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
  · exact (rewind L k (a:=a+3) (by omega) 4 0 8).mp ((h.row4 28 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row4 34 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+3) (by omega) 4 0 14).mpr v)
    omega
  · exact (g.row4 20 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 38 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 18 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 50 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (g.row8 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 34 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 44 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (g.row10 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row10 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

set_option maxHeartbeats 3200000 in
theorem inputs71 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : a%120=51) (fit : a+60≤N) :
    Beyond71.Input (read L k (a+4)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤a+4) (by omega)
  have h := grid law tr cx shape (by omega : 35≤a+4-10) (by omega)
  constructor
  · exact (rewind L k (a:=a+4) (by omega) 0 0 14).mp ((h.row0 34 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 36 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=a+4) (by omega) 0 0 16).mpr v)
    omega
  · exact (rewind L k (a:=a+4) (by omega) 0 0 18).mp ((h.row0 38 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 40 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=a+4) (by omega) 0 0 20).mpr v)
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
  · intro v
    have := (h.row2 30 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+4) (by omega) 2 0 10).mpr v)
    omega
  · exact (rewind L k (a:=a+4) (by omega) 2 0 14).mp ((h.row2 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row2 38 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+4) (by omega) 2 0 18).mpr v)
    omega
  · exact (g.row2 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 30 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 34 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 38 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 46 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 50 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (rewind L k (a:=a+4) (by omega) 4 0 6).mp ((h.row4 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row4 32 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+4) (by omega) 4 0 12).mpr v)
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
    have := (h.row6 28 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+4) (by omega) 6 3 8).mpr v)
    omega
  · exact (g.row6 16 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 24 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 40 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 48 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 56 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (h.row8 32 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+4) (by omega) 8 4 12).mpr v)
    omega
  · exact (g.row8 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 32 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 42 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 52 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row10 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row10 34 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

set_option maxHeartbeats 3200000 in
theorem inputs75 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : a%120=51) (fit : a+60≤N) :
    Beyond75.Input (read L k (a+24)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤a+24) (by omega)
  have h := grid law tr cx shape (by omega : 35≤a+24-10) (by omega)
  constructor
  · exact (rewind L k (a:=a+24) (by omega) 0 0 14).mp ((h.row0 34 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 36 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=a+24) (by omega) 0 0 16).mpr v)
    omega
  · exact (rewind L k (a:=a+24) (by omega) 0 0 18).mp ((h.row0 38 (by decide) (by decide) (by decide)).mpr (by omega))
  · intro v
    have := (h.row0 40 (by decide) (by decide) (by decide)).mp ((rewind L k (a:=a+24) (by omega) 0 0 20).mpr v)
    omega
  · exact (g.row0 22 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (h.row2 30 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+24) (by omega) 2 0 10).mpr v)
    omega
  · exact (rewind L k (a:=a+24) (by omega) 2 0 14).mp ((h.row2 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row2 38 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+24) (by omega) 2 0 18).mpr v)
    omega
  · exact (rewind L k (a:=a+24) (by omega) 4 0 2).mp ((h.row4 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row4 28 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+24) (by omega) 4 0 8).mpr v)
    omega
  · exact (rewind L k (a:=a+24) (by omega) 4 0 14).mp ((h.row4 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (g.row6 16 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (h.row8 32 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+24) (by omega) 8 4 12).mpr v)
    omega
  · exact (g.row8 22 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · exact (rewind L k (a:=a+24) (by omega) 10 4 6).mp ((h.row10 26 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (g.row10 18 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

set_option maxHeartbeats 3200000 in
theorem inputs91 (law : IsPSet L) (tr : Tracks L k N) (cx : Center L x N)
    (shape : k=60*x+59) (md : a%120=51) (fit : a+60≤N) :
    Beyond91.Input (read L k (a+27)) := by
  have six := cx.six
  have g := grid law tr cx shape (by omega : 35≤a+27) (by omega)
  have h := grid law tr cx shape (by omega : 35≤a+27-10) (by omega)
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
  · exact (g.row0 40 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 42 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row0 44 (by decide) (by decide) (by decide)).mpr (by omega)
  · intro v
    have := (g.row0 46 (by decide) (by decide) (by decide)).mp v
    omega
  · exact (g.row2 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 28 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · intro v
    have := (g.row2 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row2 40 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row2 44 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (rewind L k (a:=a+27) (by omega) 4 0 8).mp ((h.row4 28 (by decide) (by decide) (by decide) (by omega)).mpr (by omega))
  · intro v
    have := (h.row4 34 (by decide) (by decide) (by decide) (by omega)).mp ((rewind L k (a:=a+27) (by omega) 4 0 14).mpr v)
    omega
  · exact (g.row4 20 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row4 32 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row4 38 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 18 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 34 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row6 42 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row6 50 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 26 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row8 36 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row8 46 (by decide) (by decide) (by decide) (by omega)).mp v
    omega
  · exact (g.row10 24 (by decide) (by decide) (by decide) (by omega)).mpr (by omega)
  · intro v
    have := (g.row10 36 (by decide) (by decide) (by decide) (by omega)).mp v
    omega

#print axioms inputs63
#print axioms inputs67
#print axioms inputs71
#print axioms inputs75
#print axioms inputs91
end BCert.Row12.Neighbors.Six.Extra.Beyond
