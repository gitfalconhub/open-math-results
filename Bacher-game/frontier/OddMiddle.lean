import OddAdjacent

/- The middle row needed to propagate odd parity from a lower row.
   Parameter d is the middle heap, so the upper heap is d+a. -/
namespace BCert.OddRow
open EvenRay (triple options)
open PairWindow (pair)
variable {L : Set Pos} {a d J : ℕ}

def FromOdd (L : Set Pos) (a c J : ℕ) : Prop :=
  ∀ n>J, triple L a c n ↔ n%2=1

structure Bridge (L : Set Pos) (a d J : ℕ) : Prop where
  gone : Stop L a d J
  flip : ∀ r>J, r%2=0 → (triple L a d (r+d) ↔ ¬triple L a d r)
  both : ∀ N, ∃ r≥N, r%2=0 ∧ triple L a d r ∧ triple L a d (r+2)

theorem bridge (law : IsPSet L) (oa : a%2=1) (ed : d%2=0)
    (lt : a<d) (bound : d≤J)
    (size : d%4=0 ∨ (2*a<d ∧ pair d a ∈ L))
    (prev : FromOdd L a (d-a) J) : Bridge L a d J := by
  have pa : 0<a := by omega
  have gone : Stop L a d J := by
    refine ⟨by omega,?_⟩
    intro n hn on' yes
    exact ((options law pa lt (by omega : d<n)).mp yes).1 ((prev n hn).mpr on')
  have flip (r : ℕ) (hr : J<r) (er : r%2=0) :
      triple L a d (r+d) ↔ ¬triple L a d r := by
    rw [options law pa lt (by omega : d<r+d), prev _ (by omega),
      and_iff_right (by omega : ¬(r+d)%2=1),and_iff_right (gone.2 (r+d-a) (by omega) (by omega)),
      Nat.add_sub_cancel]
  refine ⟨gone,flip,?_⟩
  rcases size with small|⟨big,ok⟩
  · intro N
    by_contra! no
    have m4 := (rigid (W:=triple L a d) (by omega : 0<d) ed flip no).1
    omega
  exact adjacent law oa ed big ok ⟨J,gone⟩

theorem pair_three (law : IsPSet L) (hd : d%6=4) : pair d 3 ∈ L := by
  have p2 : pair 2 1 ∈ L := (PairWindow.subtract law 1 1 (by decide) (by decide)).mpr
    (PairWindow.diag law 1 (by decide))
  have p4 : pair 4 3 ∈ L := by
    apply (PairWindow.subtract law 1 3 (by decide) (by decide)).mpr
    rw [PairWindow.swap 1 3]
    exact fun h => (PairWindow.subtract law 2 1 (by decide) (by decide)).mp h p2
  exact (PairWindow.pair_same law (by decide : 0<3) (by omega : 0<d)
    (by decide : 0<4) hd).mpr p4

theorem bridge_three (law : IsPSet L) (hd : d%6=4) (bound : d≤J)
    (prev : FromOdd L 3 (d-3) J) : Bridge L 3 d J := by
  apply bridge law (by decide) (by omega) (by omega) bound _ prev
  by_cases h : d=4
  · exact Or.inl (by omega)
  exact Or.inr ⟨by omega,pair_three law hd⟩

#print axioms bridge
#print axioms bridge_three
end BCert.OddRow
