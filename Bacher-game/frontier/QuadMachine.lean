/- A finite identity for three coupled rows with lags 2, 3 and 4.
   The ten inputs may be arbitrary. -/
namespace BCert.Fourfold

structure Bits where
  q : Bool
  u : Bool
  v : Bool
  a : Bool
  b : Bool
  c : Bool
  f : Bool
  g : Bool
  h : Bool
  j : Bool

def move (s : Bits) : Bits :=
  let v := s.q && !s.u
  let c := !(v || s.c || s.a)
  let j := !(c || s.j || s.f)
  ⟨!s.q, s.v, v, s.b, s.c, c, s.g, s.h, s.j, j⟩

def run : Nat → Bits → Bits
  | 0,s => s
  | t+1,s => move (run t s)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem compare :
    ∀ q u v a b c f g h j : Bool,
      (run 10 ⟨q,u,v,a,b,c,f,g,h,j⟩).j = (run 18 ⟨q,u,v,a,b,c,f,g,h,j⟩).j := by
  decide +kernel

/-- The latest fourth-row outputs after ten and eighteen steps agree. -/
theorem settles (s : Bits) : (run 10 s).j = (run 18 s).j := by
  cases s
  apply compare

#print axioms settles
end BCert.Fourfold
