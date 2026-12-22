import PairSymmetric

namespace BCert.PairedMiss
open Multiset EvenRay
variable {L : Set Pos} {a b z E : ℕ}

/-- The third, fourth and fifth sites are the base z+b and its shifts
    by |b-3a| and b-a. This formula includes b=3a. -/
theorem all_five (law : IsPSet L) (ha : 0<a) (hb : 2*a<b) (hz : 0<z)
    (v : triple L a b z) :
    triple L a b (z+b+a) ∨ triple L a b (z+2*b) ∨
    triple L a (b-2*a) (z+b) ∨ triple L a (b-2*a) (z+b+((b-3*a)+(3*a-b))) ∨
    triple L a (b-2*a) (z+2*b-a) := by
  by_cases f : triple L a b (z+b+a)
  · exact .inl f
  by_cases g : triple L a b (z+2*b)
  · exact .inr (.inl g)
  have p := paired_miss law ha hb hz v f g
  have h := symmetric law ha (by omega : 0<b-2*a) (by omega) p.2.1
    (by rw [show z+b+(b-2*a)=z+2*b-2*a by omega]; exact p.2.2)
  rw [show b-2*a-a+(a-(b-2*a))=b-3*a+(3*a-b) by omega,
    show z+b+a+(b-2*a)=z+2*b-a by omega] at h
  exact .inr (.inr h)

/-- For the reversed order the fourth argument simplifies to z+3a. -/
theorem low_five (law : IsPSet L) (ha : 0<a) (hb : 2*a<b) (lo : b≤3*a) (hz : 0<z)
    (v : triple L a b z) :
    triple L a b (z+b+a) ∨ triple L a b (z+2*b) ∨
    triple L a (b-2*a) (z+b) ∨ triple L a (b-2*a) (z+3*a) ∨
    triple L a (b-2*a) (z+2*b-a) := by
  have h := all_five law ha hb hz v
  rwa [show z+b+((b-3*a)+(3*a-b)) = z+3*a by omega] at h

/-- This bound works for all b>2a, including a greater than or equal
    to the other anchor b-2a of the previous row. -/
theorem all_run (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 2*a<b)
    (prev : NoEvenAbove L a (b-2*a) E) (early : E<z+b)
    (odd : z%2=1) (hit : triple L a b z) :
    ∀ n ≥ z, ∃ y, n ≤ y ∧ y < n+2*b ∧ y%2=1 ∧ triple L a b y := by
  have cov : Covered L a b (E+a+1) := by
    intro n hn on'
    have h := odd_shift law oa (by omega : (b-2*a)%2=1) prev
      (by omega : E<n-a) (by omega)
    rwa [show n-a+a=n by omega,show n-a+(b-2*a)=n+b-3*a by omega] at h
  exact bounded_gaps law oa ob hb cov (by omega) odd hit

theorem all_unbounded (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 2*a<b)
    (prev : NoEvenAbove L a (b-2*a) E) (early : E<z+b)
    (odd : z%2=1) (hit : triple L a b z) :
    ∀ B, ∃ y > B, y%2=1 ∧ triple L a b y := by
  intro B
  obtain ⟨y,lo,_,oy,v⟩ := all_run law oa ob hb prev early odd hit (z+B+1) (by omega)
  exact ⟨y,by omega,oy,v⟩

theorem all_unit (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (hb : 2*a<b)
    (prev : NoEvenAbove L a (b-2*a) E) (small : E ≤ b) :
    ∀ n ≥ 1, ∃ y, n ≤ y ∧ y < n+2*b ∧ y%2=1 ∧ triple L a b y := by
  have h : triple L a b 1 :=
    (BacherTriple.triple_outcome law (by omega : 0<b) (by omega : 0<a)).mpr (.inl ⟨ob,oa⟩)
  exact all_run law oa ob hb prev (by omega) (by decide) h

/-- For b=2a+1 the previous row contains a unit, so even hits are
    impossible and the statement is unconditional for every odd a. -/
theorem first_run (law : IsPSet L) (oa : a%2=1) :
    ∀ n ≥ 1, ∃ y, n ≤ y ∧ y < n+2*(2*a+1) ∧ y%2=1 ∧ triple L a (2*a+1) y := by
  have prev : NoEvenAbove L a (2*a+1-2*a) 0 := by
    rw [show 2*a+1-2*a=1 by omega]
    intro n pn en h
    unfold triple at h
    rw [cons_swap n 1] at h
    have f := (BacherTriple.triple_outcome law pn (by omega : 0<a)).mp h
    rcases f with ⟨u,_⟩|⟨_,u,_⟩ <;> omega
  exact all_unit law oa (by omega) (by omega) prev (by omega)

#print axioms all_five
#print axioms low_five
#print axioms all_run
#print axioms all_unbounded
#print axioms all_unit
#print axioms first_run
end BCert.PairedMiss
