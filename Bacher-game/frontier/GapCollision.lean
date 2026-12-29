import GapArms
import GapOptimal

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! Classify an extra charge by the closest preceding absent supply.
A gap of one requires a mixed change in the actual game. A longer
gap is a shortage across a full interval of ordinary demands. -/
def bridge (p : Chain) (a j : Nat) :=
  a ≤ j ∧ ¬p.stock a ∧ ¬p.stock (j+1) ∧
    (∀ u, a ≤ u → u ≤ j → p.want u) ∧
    (∀ u, a < u → u ≤ j → p.stock u)

def collision (p : Chain) (j : Nat) := ∃ a, a < j ∧ bridge p a j

variable {p : Chain} {a j b t x : Nat} {f h : ArrayWord}

theorem latest (closed : ¬p.free j) :
    ∃ a, a ≤ j ∧ ¬p.stock a ∧ (∀ u, a ≤ u → u < j → p.want u) ∧
      ∀ u, a < u → u ≤ j → p.stock u := by
  induction j with
  | zero =>
    exact ⟨0,by omega,closed,fun _ _ _ => by omega,fun _ _ _ => by omega⟩
  | succ j ih =>
    by_cases endpt : p.stock (j+1)
    · have k : ¬p.free j := fun v => closed ⟨endpt,.inr v⟩
      obtain ⟨a,le,no,run,live⟩ := ih k
      refine ⟨a,by omega,no,fun u z l => ?_,fun u z l => ?_⟩
      · by_cases e : u = j
        · subst u
          exact byContradiction fun bad => closed ⟨endpt,.inl bad⟩
        exact run u z (by omega)
      by_cases e : u = j+1
      · exact e.symm ▸ endpt
      exact live u z (by omega)
    exact ⟨j+1,by omega,endpt,fun _ _ _ => by omega,fun _ _ _ => by omega⟩

theorem bridge_iff : p.extra j ↔ ∃ a, bridge p a j := by
  constructor
  · rintro ⟨d,n,c⟩
    obtain ⟨a,le,no,run,live⟩ := latest c
    refine ⟨a,le,no,n,fun u z l => ?_,live⟩
    by_cases e : u = j
    · exact e.symm ▸ d
    exact run u z (by omega)
  rintro ⟨a,le,no,n,run,_⟩
  exact (p.extra_iff j).mpr ⟨n,a,le,no,run⟩

theorem disjoint {i u : Nat} (one : bridge p a i) (two : bridge p u j)
    (lt : i < j) : i < u := by
  by_cases h : i < u
  · exact h
  exact False.elim (one.2.2.1 (two.2.2.2.2 (i+1) (by omega) (by omega)))

theorem source (law : Recurs f h) (hb : 2 ≤ b) (hx : 2*t < x)
    (le : b+j+1 ≤ t) (w : (column f b t x).want j) :
    (column f b t x).stock (j+1) ∨ (column f b t x).stock j ∨
      mixed h (b+j+1) (place t x (b+j)) := by
  have e : 2*(b+j+1) < place t x (b+j+1) := by unfold place; omega
  have ans := parents law (by omega) e w
  rw [Nat.add_sub_cancel,← previous le] at ans
  simp only [column,rowStock,←Nat.add_assoc]
  exact ans

theorem classify (law : Recurs f h) (hb : 2 ≤ b) (hx : 2*t < x)
    (le : b+j+1 ≤ t) (fee : (column f b t x).extra j) :
    mixed h (b+j+1) (place t x (b+j)) ∨ collision (column f b t x) j := by
  obtain ⟨a,span⟩ := bridge_iff.mp fee
  by_cases v : a < j
  · exact .inr ⟨a,v,span⟩
  have eq : a=j := by have := span.1; omega
  subst a
  rcases source law hb hx le fee.1 with bad | bad | paid
  · exact False.elim (fee.2.1 bad)
  · exact False.elim (span.2.1 bad)
  exact .inl paid

#print axioms bridge_iff
#print axioms disjoint
#print axioms source
#print axioms classify
end
end BCert.GapCut
