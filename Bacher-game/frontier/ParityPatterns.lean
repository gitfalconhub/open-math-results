import PatternCount
import ParitySites

/-!
Mixed differences use an even translation. We can therefore
prescribe the parity of the starting point of a pattern as well.
In particular at least almost half of each parity are marked.
-/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section

variable {L : ℕ}

def onParity (k a n c : ℕ) (v : Fin L → Bool) :=
  (patternSet k a (2*n) v).filter fun r => r%2=c

theorem parityPatterns (A d : ℕ) (hd : 0 < d) (v : Fin L → Bool) (hl : 2 ≤ L) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ 2*n → ∀ a c : ℕ, c<2 →
      A*n ≤ (A+1)*2^L*(onParity (p^(j*d+1)) a n c v).card := by
  obtain ⟨H,K,pos,smooth⟩ := boxProbability v hl (2*A)
  obtain ⟨b,safe⟩ := blockCount d L H (4*A+3) (by omega)
  refine ⟨b+barrier d K+d+2,?_⟩
  intro p j n hp odd gt hj wide a c hc
  let _ : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨s,full,inside⟩ := safe hp (by omega) hj wide a
  have cut := safeHalf (a:=a) hc (s:=s) (by
    intro r h
    obtain ⟨u,v,_⟩ := inside r h
    exact ⟨u,by omega⟩) full
  refine patternLoss cut ?_
  apply gapMass (d:=d) hp.pos (2*A) L (s.filter fun r => r%2=c) _ (fun t => 2*p^j*t)
    (fun r t => AllSigns v (angles p j d r L t))
  · intro r hr
    have ok := (inside r (mem_filter.mp hr).1).2.2
    have means := blockMean hp odd hj hd (by omega) pos (by omega) ok
    exact smooth p d hp.pos (angles p j d r L) (fun _ _ => unit _) means
  intro t ht r hr h
  obtain ⟨hr',par⟩ := mem_filter.mp hr
  obtain ⟨lo,hi,ok⟩ := inside r hr'
  have up := Nat.mul_le_mul_left (2*p^j) ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega,
    markString hp (by omega) hj ok v h⟩,?_⟩
  rw [Nat.mul_assoc 2]
  omega

def parityMarks (k a n c : ℕ) :=
  (Ico a (a+2*n)).filter fun r => r%2=c ∧ EvenInverse k r

def pairBit (b : Bool) (i : Fin 2) : Bool := if i.val=0 then true else b

theorem pairSubset (k a n c : ℕ) (b : Bool) :
    onParity k a n c (pairBit b) ⊆ parityMarks k a n c := by
  intro r h
  obtain ⟨u,par⟩ := mem_filter.mp h
  obtain ⟨v,_,q⟩ := mem_filter.mp u
  exact mem_filter.mpr ⟨v,par,by simpa [pairBit] using q 0⟩

theorem pairSplit (k a n c : ℕ) :
    Disjoint (onParity k a n c (pairBit false)) (onParity k a n c (pairBit true)) := by
  rw [disjoint_left]
  intro r u v
  have f := (mem_filter.mp (mem_filter.mp u).1).2.2 (1 : Fin 2)
  have g := (mem_filter.mp (mem_filter.mp v).1).2.2 (1 : Fin 2)
  exact (show ¬EvenInverse k (r+1) by simpa [pairBit] using f)
    (by simpa [pairBit] using g)

theorem parityMass (A d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ 2*n → ∀ a c : ℕ, c<2 →
      A*n ≤ (A+1)*2*(parityMarks (p^(j*d+1)) a n c).card := by
  obtain ⟨B₀,u⟩ := parityPatterns A d hd (pairBit false) (by decide)
  obtain ⟨B₁,v⟩ := parityPatterns A d hd (pairBit true) (by decide)
  refine ⟨B₀+B₁,?_⟩
  intro p j n hp odd gt hj wide a c hc
  have r := u hp odd (by omega) hj wide a c hc
  have s := v hp odd (by omega) hj wide a c hc
  set k := p^(j*d+1)
  have le := card_le_card (union_subset (pairSubset k a n c false) (pairSubset k a n c true))
  rw [card_union_of_disjoint (pairSplit k a n c)] at le
  have z := Nat.mul_le_mul_left ((A+1)*2^2) le
  rw [Nat.mul_add] at z
  have q := le_trans (Nat.add_le_add r s) z
  rw [show (A+1)*2^2*(parityMarks k a n c).card =
    2*((A+1)*2*(parityMarks k a n c).card) by ring] at q
  omega

#print axioms parityPatterns
#print axioms pairSplit
#print axioms parityMass
end
end BCert.Box
