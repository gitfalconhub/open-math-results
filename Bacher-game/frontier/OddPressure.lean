import ParityPatterns

/-!
If a Boolean prediction can never coexist with a mark on one
of the two parities, its density on that parity is at most a
number arbitrarily close to one half.
-/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section

def selected (y : ℕ → Prop) (a n c : ℕ) :=
  (Ico a (a+2*n)).filter fun r => r%2=c ∧ y r

theorem separateMarks {a n k c : ℕ} {y : ℕ → Prop}
    (conflict : ∀ r, a≤r → r<a+2*n → r%2=c → EvenInverse k r → ¬y r) :
    (selected y a n c).card + (parityMarks k a n c).card ≤ n := by
  have no : Disjoint (selected y a n c) (parityMarks k a n c) := by
    rw [disjoint_left]
    intro r h q
    obtain ⟨m,par,hit⟩ := mem_filter.mp h
    exact conflict _ (mem_Ico.mp m).1 (mem_Ico.mp m).2 par (mem_filter.mp q).2.2 hit
  rw [← card_union_of_disjoint no]
  apply le_trans _ (halfBound a n c)
  apply card_le_card
  intro r u
  rcases mem_union.mp u with h|h
  · exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩

theorem ceilingParity {A n x z : ℕ} (lower : A*n ≤ (A+1)*2*z)
    (size : x+z ≤ n) : (A+1)*2*x ≤ (A+2)*n := by
  have u := Nat.mul_le_mul_left ((A+1)*2) size
  rw [Nat.mul_add] at u
  have q : (A+1)*2*n = (A+2)*n + A*n := by ring
  omega

theorem rare (A d : ℕ) (hd : 0<d) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ 2*n → ∀ a c : ℕ, c<2 → ∀ y : ℕ → Prop,
      (∀ r, a≤r → r<a+2*n → r%2=c → EvenInverse (p^(j*d+1)) r → ¬y r) →
      (A+1)*2*(selected y a n c).card ≤ (A+2)*n := by
  obtain ⟨B,count⟩ := parityMass A d hd
  refine ⟨B,?_⟩
  intro p j n hp odd gt hj wide a c hc y conflict
  exact ceilingParity (count hp odd gt hj wide a c hc) (separateMarks conflict)

#print axioms separateMarks
#print axioms rare
end
end BCert.Box
