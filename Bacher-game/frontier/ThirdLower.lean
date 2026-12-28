import PatternCount
import SumGaps

/-!
Count odd gaps between successive marked sites. Every such gap
requires its own changing edge, even when the gap exceeds one.
-/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section

def endsOnly (g : ℕ) (i : Fin (2*g+2)) : Bool :=
  decide (i.val=0 ∨ i.val=2*g+1)

theorem gapContains (k a n g : ℕ) :
    patternSet k a n (endsOnly g) ⊆ gapSet (EvenInverse k) a n g := by
  intro r hr
  obtain ⟨mem,endpt,bits⟩ := mem_filter.mp hr
  refine mem_filter.mpr ⟨mem,by omega,?_,?_,?_⟩
  · exact (bits ⟨0,by omega⟩).mpr (by simp [endsOnly])
  · exact (bits ⟨2*g+1,by omega⟩).mpr (by simp [endsOnly])
  intro u lo hi h
  have f := (bits ⟨u,by omega⟩).mp h
  simp only [endsOnly,decide_eq_true_eq] at f
  omega

theorem severalGaps (A d L : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ n → ∀ a g : ℕ, g < L →
      A*n ≤ (A+1)*4^(g+1) * (gapSet (EvenInverse (p^(j*d+1))) a n g).card := by
  induction L with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ L ih =>
    obtain ⟨u,left⟩ := ih
    obtain ⟨v,right⟩ := patterns A d hd (endsOnly L) (by omega)
    refine ⟨u+v,?_⟩
    intro p j n hp odd big hj wide a g lt
    by_cases h : g<L
    · exact left hp odd (by omega) hj wide a g h
    have e : g=L := by omega
    subst g
    have count := right hp odd (by omega) hj wide a
    have pow : (2:ℕ)^(2*L+2) = 4^(L+1) := by
      rw [show 2*L+2=2*(L+1) by omega,pow_mul]
      rfl
    rw [pow] at count
    exact count.trans (Nat.mul_le_mul_left _ (card_le_card (gapContains _ _ _ _)))

theorem thirdLower (M d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ n → ∀ (a : ℕ) (y : ℕ → Prop),
      (∀ r, a≤r → r≤a+n → EvenInverse (p^(j*d+1)) r → (y r ↔ r%2=0)) →
      M*n ≤ (3*M+1)*((Ico a (a+n)).filter fun r => ¬(y r ↔ y (r+1))).card := by
  obtain ⟨A,L,_,compute⟩ := gapTotal M
  obtain ⟨B,count⟩ := severalGaps A d L hd
  refine ⟨B,?_⟩
  intro p j n hp odd big hj wide a y force
  exact compute _ n _ (count hp odd big hj wide a) (sumGaps force)

#print axioms gapContains
#print axioms severalGaps
#print axioms thirdLower
end
end BCert.Box
