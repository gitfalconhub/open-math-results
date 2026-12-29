import CrossingSite

namespace BCert.CrossingTime
open Counterflow Advance
open BCert.Row12.SecondStrip (r3 r4 three four)
variable {L : Field} {k j r t z : Nat}

def clean (t z : Nat) := small t z && (t != 3 || decide (20 ≤ z))

/-- Only these three short windows in row 2k−4 need be regular. -/
def Ready (L : Field) (k j r : Nat) : Prop :=
  ∀ t z, clean t z = true → Regular L (2*k-4) (col k j r t z)

structure View (w : Surface) : Prop where
  main : ∀ a t z k, near a t z = true →
    r4 k (w.E a t z) (w.E (a+1) t z) (w.E a t (z-1))
      (w.H a t (z-1)) (w.E a (t+1) (z+a))
  next : ∀ a t z k, near a t z = true →
    r3 k (w.D a t z) (w.D (a+1) t z) (w.D a t (z-1)) (w.H a t z)
  mixed : ∀ a t z k, (near a t z && gate a t == 1) = true →
    r4 k (w.H a t z) (w.D (a+1) t z) (w.H (a+1) t z)
      (w.H a t (z-1)) (w.E a t z)
  shut : ∀ a t z, (near a t z && gate a t == 0) = true → w.H a t z → False
  offE : ∀ t z, (clean t z && z%2==1)=true → w.E 4 t z → False
  offD : ∀ t z, (clean t z && z%2==1)=true → w.D 4 t z → False
  offH : ∀ t z, (clean t z && z%2==1)=true → w.H 4 t z → False
  invE : ∀ t z k, (clean t z && z%2==0)=true → inv k (w.E 4 t z) (w.E 4 (t+1) (z+4))
  invH : ∀ t z k, (clean t z && z%2==0 && gate 4 t == 1)=true →
    inv k (w.H 4 t z) (w.E 4 t z)
  invD : ∀ t z k, (clean t z && z%2==0)=true → inv k (w.D 4 t z) (w.H 4 t z)

theorem vacant (p : Band k j r) (good : Ready L k j r)
    (ok : (clean t z && z%2==1)=true) :
    ¬(tile L k j r).E 4 t z ∧ ¬(tile L k j r).D 4 t z ∧ ¬(tile L k j r).H 4 t z := by
  have b := p.late
  have f := p.fit
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  exact evenOff (good t z ok.1) (by omega) ((parity p).trans ok.2)

theorem carrying (p : Band k j r) (good : Ready L k j r)
    (ok : (clean t z && z%2==0)=true) :
    let w := tile L k j r
    (w.E 4 t z ↔ ¬w.E 4 (t+1) (z+4)) ∧
    (w.H 4 t z ↔ gate 4 t=1 ∧ ¬w.E 4 t z) ∧
    (w.D 4 t z ↔ ¬w.H 4 t z) := by
  have b := p.late
  have f := p.fit
  have ht := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  have a0 := evenOn (good _ _ ok.1) (by omega) ((parity p).trans ok.2)
  rw [EvenRule,lag p (by decide) ht.1,opened p (by decide) ht.1] at a0
  exact a0

theorem view (R : Laws L) (p : Band k j r) (good : Ready L k j r) :
    View (tile L k j r) := by
  have b := p.late
  have f := p.fit
  have neu {a t z : Nat} (h : near a t z = true) : a≤4 ∧ small t z=true := by
    simpa only [near,Bool.and_eq_true,decide_eq_true_eq] using h
  constructor
  · intro a t z u loc
    apply four
    obtain ⟨ha,ht⟩ := neu loc
    have eq := R.left (by omega : 2 ≤ 2*k-a) (room p ht)
    rw [show 2*k-a-1=2*k-(a+1) by omega,west p ht,lag p ha ht] at eq
    exact eq.trans ⟨fun h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.2,h.2.2.1⟩⟩
  · intro a t z u loc
    apply three
    obtain ⟨ha,ht⟩ := neu loc
    have eq := R.right (by omega : 2 ≤ 2*k-a) (room p ht)
    rw [show 2*k-a-1=2*k-(a+1) by omega,west p ht] at eq
    exact eq
  · intro a t z u loc
    apply four
    simp only [Bool.and_eq_true,beq_iff_eq] at loc
    obtain ⟨ha,ht⟩ := neu loc.1
    have eq := R.middle (by omega : 2 ≤ 2*k-a) (room p ht)
    rw [show 2*k-a-1=2*k-(a+1) by omega,west p ht,opened p ha ht,
        and_iff_right loc.2] at eq
    exact eq
  · intro a t z loc
    simp only [Bool.and_eq_true,beq_iff_eq] at loc
    obtain ⟨ha,ht⟩ := neu loc.1
    exact switchOff R (by omega : 2 ≤ 2*k-a) (room p ht)
      ((opened p ha ht).trans loc.2)
  · exact fun _ _ h => (vacant p good h).1
  · exact fun _ _ h => (vacant p good h).2.1
  · exact fun _ _ h => (vacant p good h).2.2
  · exact fun _ _ u h => Counterflow.reverse u (carrying p good h).1
  · intro t z u loc
    obtain ⟨l,g⟩ := (Bool.and_eq_true _ _).mp loc
    exact Counterflow.reverse u
      ((carrying p good l).2.1.trans (and_iff_right (beq_iff_eq.mp g)))
  · exact fun _ _ u h => Counterflow.reverse u (carrying p good h).2.2

#print axioms view
end BCert.CrossingTime
