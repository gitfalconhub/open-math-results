import PulseTriple

/-!
A direct two-pin obstruction in the already verified surface rules.
The proposition at the earlier time has no assumption on neighboring
ordinary bits in the same physical row.
-/
namespace BCert.Counterflow

theorem darkStep (w : Surface) (r : Rules w)
    (low : ¬w.E 0 1 24) (lit : w.H 2 0 20) : ¬w.E 0 3 24 := by
  have a : w.D 5 2 19 := Classical.byContradiction (r.drift 5 2 19 rfl)
  have b : w.D 5 2 21 := Classical.byContradiction (r.drift 5 2 21 rfl)
  have c : w.D 4 2 20 := Classical.byContradiction fun no =>
    r.next 4 2 20 0 rfl no (r.next 5 2 20 2 rfl a)
      (r.next 4 2 19 1 rfl a) (r.shut 4 2 20 rfl)
  have d : w.D 4 2 22 := Classical.byContradiction fun no =>
    r.next 4 2 22 0 rfl no (r.next 5 2 22 2 rfl b)
      (r.next 4 2 21 1 rfl b) (r.shut 4 2 22 rfl)
  have e : w.D 3 2 21 := Classical.byContradiction fun no =>
    r.next 3 2 21 0 rfl no (r.next 4 2 21 2 rfl c)
      (r.next 3 2 20 1 rfl c) (r.shut 3 2 21 rfl)
  have f : w.D 3 2 23 := Classical.byContradiction fun no =>
    r.next 3 2 23 0 rfl no (r.next 4 2 23 2 rfl d)
      (r.next 3 2 22 1 rfl d) (r.shut 3 2 23 rfl)
  have hOff : ¬w.H 1 2 22 := fun h =>
    r.next 2 2 22 0 rfl (fun hd => r.mixed 1 2 22 1 rfl hd h)
      (r.next 3 2 22 2 rfl e) (r.next 2 2 21 1 rfl e)
      (fun hh => r.mixed 1 2 22 2 rfl hh h)
  have eOff : ¬w.E 1 2 24 := fun u =>
    r.mixed 1 2 23 0 rfl (fun v => r.main 1 2 24 3 rfl v u)
      (r.next 2 2 23 1 rfl f) (r.mixed 2 2 23 1 rfl f) hOff
      (fun v => r.main 1 2 24 2 rfl v u)
  have lower : w.E 2 1 22 := Classical.byContradiction fun no =>
    r.invE 2 0 20 0 rfl (fun v => r.invH 2 0 20 1 rfl v lit) no
  have source : w.E 1 1 23 := Classical.byContradiction fun no =>
    r.main 1 1 23 0 rfl no (r.main 2 1 23 2 rfl lower)
      (r.main 1 1 22 1 rfl lower) (r.shut 1 1 22 rfl) eOff
  exact fun prev => r.main 0 1 24 0 rfl low (r.main 1 1 24 2 rfl source)
    (r.main 0 1 23 1 rfl source) (r.shut 0 1 23 rfl) (r.main 0 2 24 4 rfl prev)

open BCert.Row12 BCert.Row12.Horizon BCert.Row12.Powers
variable {L : Set Pos} {k a : ℕ}

theorem keepZero (law : IsPSet L) (hk : 12 ≤ k) (dv : k%3 ≠ 0)
    (lo : 17 ≤ a) (hi : a+19 ≤ width k)
    (low : ¬Ends.atHeap L k (a+1)) (lit : earlyUpper L k a) :
    ¬Travel.sample L k (k/3-1) (a+1) := by
  have fit : a+1 < k := by unfold width at hi; omega
  have prev : ¬earlyLower L k (a+1) :=
    fun v => low (fast_mono law hk (by omega) fit v)
  have gate := (upper_read (a:=a) (j:=0) law hk (by omega) (by omega)).mpr lit
  exact fun v => darkStep (read L k a) (rules (temperature law) (strip dv lo hi))
    (fun u => prev ((prior L k a 1).mp u)) gate ((beforePrior L k a 1).mpr v)

#print axioms darkStep
#print axioms keepZero

end BCert.Counterflow

namespace BCert.Row12.Neighbors
open Horizon Powers
variable {L : Set Pos} {N k j r : ℕ}

theorem Tracks.stableOdd (t : Tracks L k N) (law : IsPSet L)
    (lo : 19 ≤ r) (fit : r ≤ N) (mod : r%4=3) (late : k/3-1 ≤ j) :
    ¬Travel.sample L k j r := by
  have big := t.high
  have side := t.side
  have low : ¬Ends.atHeap L k r :=
    fun u => by have := (t.below r (by omega) fit).mp u; omega
  rcases lt_trichotomy j (k/3) with lt|eq|gt
  · have hold := Counterflow.keepZero (a:=r-1) law (by omega) (by omega) (by omega)
      (by unfold width fastTime; omega) (by rw [show r-1+1=r by omega]; exact low)
      ((t.top _ (by omega) (by omega) (by omega)).mpr (by omega))
    rwa [show r-1+1=r by omega,show k/3-1=j by omega] at hold
  · subst j
    exact t.low law (by omega) fit (by omega)
  rw [future law (by omega) (by omega)]
  exact low

theorem stablePrimes (law : IsPSet L) (none : ¬Progression.Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%12=11 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        ∀ r t : ℕ, 19 ≤ r → r ≤ N → r%4=3 → k/3-1 ≤ t →
          ¬Travel.sample L k t r := by
  obtain ⟨d,hd,good⟩ := primes law none N
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,hp,hprime,mod,all⟩ := good u
  exact ⟨p,hp,hprime,mod,fun j r t lo fit res ht =>
    (all j).stableOdd law lo fit res ht⟩

#print axioms Tracks.stableOdd
#print axioms stablePrimes
end BCert.Row12.Neighbors

