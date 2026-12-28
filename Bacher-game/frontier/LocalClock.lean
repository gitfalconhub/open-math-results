import TailEvent
import FreeReads

/-!
Decisions on row i-1 only. A possible gain requires a failure of a
vertical toggle and a free output. A split needs one specified
north bit and three neighboring vacancies.
-/
namespace BCert.Second.Trace
open BCert.Window BCert.Window.Runs
open Classical
noncomputable section

def gainGate (p : Field) (i x : Nat) :=
  ¬p.E (i-1) (x+i) ∧ ¬clear p i x

def splitGate (p : Field) (i x : Nat) :=
  p.E (i-1) (x+i) ∧ ¬p.E (i-1) (x+i-2) ∧
  ¬p.E (i-1) (x-i) ∧ ¬p.E (i-1) (x-i+2)

def readGate (p : Field) (i x : Nat) := gainGate p i x ∨ splitGate p i x

def marks (p : Field) (i n r : Nat) :=
  readGate p i (atX i (2*n+1) r)

def horizontal (p : Field) (i n : Nat) : Word := band p i (2*n)

variable {p : Field} {i x n r T : Nat}

theorem gains (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (newBit : p.E i (x+i)) (oldBit : ¬p.E i (x-i)) : gainGate p i x := by
  have w := (l.e (by omega) (by omega)).mp newBit
  refine ⟨w.1,fun c => w.2.2.1 ?_⟩
  rw [Nat.add_sub_cancel]
  exact (free l d (by omega) (by omega) c).mpr oldBit

theorem splits (l : Laws p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/i)%2=0) (c : ((x+i-2)/i)%2=0)
    (left : p.E i (x+i-2)) (off : ¬p.E i (x+i))
    (old : p.E i (x-i)) (right : p.E i (x-i+2)) : splitGate p i x :=
  ⟨(limits l hi hx b c).2.2.2 off left old,
    ((l.e (by omega) (by omega)).mp left).1,
    ((l.e (by omega) (by omega)).mp old).1,
    ((l.e (by omega) (by omega)).mp right).1⟩

theorem local_gate (l : Laws p) (d : DLaw p) (hi : 6≤i) (hn : 1≤n)
    (hr : 1≤r) (fit : 2*r<i) (safe : ¬marks p i n r) :
    (horizontal p i (n+1) r → horizontal p i n r) ∧
    (horizontal p i (n+1) (r-1) → horizontal p i n r →
      horizontal p i n (r+1) → horizontal p i (n+1) r) := by
  obtain ⟨hx,b,c⟩ := nextBand (t:=2*n) hi (by omega) (by omega) hr fit
  let x := atX i (2*n+1) r
  have place : x = atX i (2*n) r + i := jump _ _ _
  have a : atX i (2*(n+1)) r=x+i := by rw [show 2*(n+1)=2*n+1+1 by omega,jump]
  have u : atX i (2*(n+1)) (r-1)=x+i-2 := by unfold atX at a ⊢; omega
  have v : atX i (2*n) r=x-i := by omega
  have z : atX i (2*n) (r+1)=x-i+2 := by unfold atX at v ⊢;omega
  unfold horizontal band
  rw [a,u,v,z]
  constructor
  · intro yes
    exact Classical.byContradiction fun no => safe (.inl (gains l d hi hx yes no))
  intro left old right
  exact Classical.byContradiction fun off =>
    safe (.inr (splits l hi hx b c left off old right))

def latest (p : Field) (i r : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => if 1≤n ∧ marks p i n r then n+1 else latest p i r n

theorem latest_bounds (p : Field) (i r T : Nat) :
    1 ≤ latest p i r T ∧ latest p i r T ≤ max 1 T := by
  induction T with
  | zero => simp [latest]
  | succ n ih => rw [latest];split <;> omega

theorem latest_after (hn : 1≤n) (le : n<T) (q : marks p i n r) :
    n < latest p i r T := by
  induction T with
  | zero => omega
  | succ j ih =>
    rw [latest]
    split
    · omega
    · rename_i no
      by_cases same : j=n
      · exact (no (by rwa [same,and_iff_right hn])).elim
      exact ih (by omega)

def localClock (p : Field) (i T r : Nat) := latest p i r T

theorem clock_ok (l : Laws p) (d : DLaw p) (hi : 6≤i) (ht : 1≤T)
    (hr : 1≤r) (fit : 2*r<i) :
    localClock p i T r ≤ T ∧ Regular (horizontal p i) (localClock p i T r) T r := by
  have h := latest_bounds p i r T
  unfold localClock
  refine ⟨by omega,?_⟩
  intro n lo up
  exact local_gate l d hi (by omega) hr fit (fun e =>
    (Nat.not_lt.mpr lo) (latest_after (by omega) up e))

#print axioms gains
#print axioms splits
#print axioms local_gate
#print axioms latest_after
#print axioms clock_ok
end
end BCert.Second.Trace
