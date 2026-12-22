import PairEdge

namespace BCert.PairedMiss
open EvenRay
variable {L : Set Pos} {a b z E : ℕ}

/-- Failure of both forward jumps forces a hit in the earlier row at
    one of three explicit positions. No parity or high-seed hypothesis. -/
theorem five_way (law : IsPSet L) (ha : 0<a) (hb : 3*a<b) (hz : 0<z)
    (v : triple L a b z) :
    triple L a b (z+b+a) ∨ triple L a b (z+2*b) ∨
    triple L a (b-2*a) (z+b) ∨ triple L a (b-2*a) (z+2*b-3*a) ∨
    triple L a (b-2*a) (z+2*b-a) := by
  by_cases f : triple L a b (z+b+a)
  · exact .inl f
  by_cases g : triple L a b (z+2*b)
  · exact .inr (.inl g)
  have p := paired_miss law ha (by omega) hz v f g
  have h := force law ha (by omega : a < b-2*a) (by omega) p.2.1
    (by rw [show z+b+a+(b-2*a-a)=z+2*b-2*a by omega]; exact p.2.2)
  rw [Nat.add_sub_cancel,show z+b+a+(b-2*a-a)-a=z+2*b-3*a by omega,
    show z+b+a+(b-2*a)=z+2*b-a by omega] at h
  exact .inr (.inr h)

/-- A single odd hit suffices as soon as z+b exceeds the previous
    row's bound on even hits. E can be zero, and need not be attained. -/
theorem early_run (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 3*a<b)
    (prev : NoEvenAbove L a (b-2*a) E) (early : E<z+b)
    (odd : z%2=1) (hit : triple L a b z) :
    ∀ n ≥ z, ∃ y, n ≤ y ∧ y < n+2*b ∧ y%2=1 ∧ triple L a b y := by
  have h := (tail_iff law oa (by omega : (b-2*a)%2=1) (by omega) E).mp prev
  have cov : Covered L a b (E+a+1) := by
    intro n hn on'
    rw [show n+b-3*a=n+(b-2*a-a) by omega]
    exact h _ (by omega) on'
  exact bounded_gaps law oa ob (by omega) cov (by omega) odd hit

theorem early_unbounded (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 3*a<b)
    (prev : NoEvenAbove L a (b-2*a) E) (early : E<z+b)
    (odd : z%2=1) (hit : triple L a b z) :
    ∀ B, ∃ y > B, y%2=1 ∧ triple L a b y := by
  intro B
  obtain ⟨y,lo,_,oy,v⟩ := early_run law oa ob hb prev early odd hit (z+B+1) (by omega)
  exact ⟨y,by omega,oy,v⟩

/-- The unit-heap theorem gives the starting hit for free if E ≤ b. -/
theorem unit_run (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 3*a<b)
    (prev : NoEvenAbove L a (b-2*a) E) (small : E ≤ b) :
    ∀ n ≥ 1, ∃ y, n ≤ y ∧ y < n+2*b ∧ y%2=1 ∧ triple L a b y := by
  have h : triple L a b 1 :=
    (BacherTriple.triple_outcome law (by omega : 0<b) (by omega : 0<a)).mpr (.inl ⟨ob,oa⟩)
  exact early_run law oa ob hb prev (by omega) (by decide) h

#print axioms five_way
#print axioms early_run
#print axioms early_unbounded
#print axioms unit_run
end BCert.PairedMiss
