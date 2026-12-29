import FlowLine
namespace BCert.Row12.Neighbors
open Window Progression Horizon
variable {L : Set Pos} {k : ℕ}

/-- Earlier sites 21 through 29 must read 0x010y010 with x or y true. -/
def Nine (L : Set Pos) (k : ℕ) : Prop :=
  let v := Travel.sample L k (k/3)
  ¬ v 21 ∧ (v 22 ∨ v 26) ∧ ¬ v 23 ∧ v 24 ∧ ¬ v 25 ∧
    ¬ v 27 ∧ v 28 ∧ ¬ v 29

theorem Tracks.nine (tr : Tracks L k 29) (law : IsPSet L) : Nine L k :=
  ⟨tr.low law (by decide : 2≤21) (by decide) (by decide),
   tr.either law (by decide : 21≤21) (by decide) (by decide),
   tr.low law (by decide : 2≤23) (by decide) (by decide),
   tr.highBit law (by decide : 6≤24) (by decide) (by decide),
   tr.low law (by decide : 2≤25) (by decide) (by decide),
   tr.low law (by decide : 2≤27) (by decide) (by decide),
   tr.highBit law (by decide : 6≤28) (by decide) (by decide),
   tr.low law (by decide : 2≤29) (by decide) (by decide)⟩

theorem nineRows (law : IsPSet L) (none : ¬Family) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%12=11 ∧
      ∀ j : ℕ, Nine L (p^(d*j+1)) := by
  obtain ⟨d,pos,rows⟩ := primes law none 29
  refine ⟨d,pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,test⟩ := rows u
  exact ⟨p,gt,hp,mod,fun j => (test j).nine law⟩

/-- Only primes are needed. -/
theorem family_if_missing (law : IsPSet L) (c : ℕ)
    (test : ∀ p, c < p → p.Prime → p%12=11 → ¬Nine L p) : Family := by
  by_contra none
  obtain ⟨_,_,rows⟩ := nineRows law none
  obtain ⟨p,gt,hp,mod,all⟩ := rows c
  exact test p gt hp mod (by simpa using all 0)

#print axioms Tracks.nine
#print axioms nineRows
#print axioms family_if_missing
end BCert.Row12.Neighbors
