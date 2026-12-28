import ChainBand
import ChainArithmetic

/-!
Moving the top pile down by one cannot win at the relevant endpoints.
For the fourth interval, only a single application of stepG is needed.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x s c : ℕ}

/-- Two successive applications of the interval propagation lemma. -/
theorem threeSweep (law : IsPSet L) (hx : x%2=0) (hs : s%2=1)
    (lo : 7 ≤ s) (skip : s≠9) (large : s-1≤x) :
    Q L x (3*x-1) (s*x-1) := by
  obtain ⟨p,q,i,j,ep,eq,xp,pt,pq,qt,ei,ej,il,iu,jl,ju⟩ :=
    offsets hx hs lo skip large
  have comm : (s-1)*x+x=s*x := by
    rw [← Nat.succ_mul,show (s-1).succ=s by omega]
  have prev := evenMul hx (s-1)
  have ec := evenMul hx s
  have tall := Nat.mul_le_mul_right x lo
  have base := start law (by omega) hx (by omega) xp ep ei il iu
  have second := start law (by omega) hx (by omega) (by omega) eq ej jl ju
  refine sweep (y:=3*x) law (by omega) hx (by omega) (by omega) eq (by omega)
      second ?_ (by omega) qt le_rfl
  intro b eb qb be
  rw [show b-1-x=b-x-1 by omega,show s*x-1-x=(s-1)*x-1 by omega]
  exact sweep (y:=2*x) law (by omega) hx (by omega) xp.le ep (by omega)
    base (fun v ev pv vt => firstInterval (j:=s-1) law (by omega) hx (by omega)
      (by omega) ev (by omega) vt)
    (by omega) (by omega) (by omega)

/-- At 9 the quotient is two, so no offsets are necessary. -/
theorem noHighThree (law : IsPSet L) (hx : x%2=0) (hs : s%2=1)
    (lo : 7 ≤ s) (large : s-1≤x) :
    ¬Q L x (3*x) (s*x-1) := by
  by_cases special : s=9
  · subst s
    apply down₁ law (by omega)
    exact evenBand (j:=2) law (by omega) (by omega) (by omega) (by omega)
      (by decide) (by omega) (by omega)
  exact down₂ law (by omega) (threeSweep law hx hs lo special large)

/-- One more step at the boundary. -/
theorem noHighFour (law : IsPSet L) (hx : x%2=0) (pc : 0<c)
    (large : 8*c-2≤x) : ¬Q L x (4*x) (8*c*x-1) := by
  have prev := threeSweep (s:=8*c-1) law hx (by omega) (by omega) (by omega) (by omega)
  have comm : (8*c-1)*x+x=8*c*x := by
    rw [← Nat.succ_mul,show (8*c-1).succ=8*c by omega]
  have prod : (2*c)*(4*x-2)+4*c=8*c*x := by
    rw [show 4*c=(2*c)*2 by ring,← Nat.mul_add,show 4*x-2+2=4*x by omega]
    ring
  have ec := evenMul hx (8*c)
  have tall := Nat.mul_le_mul_right x (by omega : 8≤8*c)
  have base := start (j:=2*c) (w:=8*c*x-1) (q:=4*x-2)
    law (by omega) hx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  apply down₂ law (by omega)
  apply stepG law (by omega) hx (by omega) (by omega) (by omega) (by omega) base
  rw [show 4*x-1-x=3*x-1 by omega,show 8*c*x-1-x=(8*c-1)*x-1 by omega]
  exact prev

#print axioms threeSweep
#print axioms noHighThree
#print axioms noHighFour
end BCert.Chain
