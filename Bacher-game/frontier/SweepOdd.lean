import PatternCount

/-!
Every digit-pool translation is even. Work on double the requested
span and remove all starts of the other parity before translating.
-/
namespace BCert.Sweep
open Box Finset
open scoped Classical
noncomputable section
variable {A p a d j n L H : ℕ}

theorem half (s : Finset ℕ) (inside : ∀ r ∈ s, a ≤ r ∧ r < a+2*n)
    (wide : (4*A+3)*(2*n) ≤ (4*A+3+1)*s.card) :
    (2*A+1)*n ≤ (2*A+1+1)*(s.filter fun r => r%2=a%2).card := by
  have small : (s.filter fun r => ¬r%2=a%2).card ≤ n := by
    rw [← card_range n]
    apply card_le_card_of_injOn (fun i => (i-a)/2)
    · intro i hi
      have ⟨_,u⟩ := inside i (mem_filter.mp hi).1
      exact mem_range.mpr (show (i-a)/2<n by omega)
    intro i hi j hj eq
    have ⟨l,u⟩ := inside i (mem_filter.mp hi).1
    have ⟨m,v⟩ := inside j (mem_filter.mp hj).1
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    change (i-a)/2=(j-a)/2 at eq
    omega
  have count := card_filter_add_card_filter_not (s:=s) (fun r => r%2=a%2)
  have mass := Nat.mul_le_mul_left (4*A+3+1) small
  rw [← count,Nat.mul_add] at wide
  ring_nf at wide mass ⊢
  omega

def alternate (k a n : ℕ) (v : Fin L → Bool) :=
  (patternSet k a (2*n) v).filter (fun i => i%2=a%2)

set_option maxHeartbeats 750000 in
theorem strings (A d : ℕ) (hd : 0 < d) (v : Fin L → Bool) (hl : 2 ≤ L) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ n → ∀ a : ℕ,
      A*n ≤ (A+1)*2^L*(alternate (p^(j*d+1)) a n v).card := by
  obtain ⟨H,K,pos,smooth⟩ := boxProbability v hl (2*A)
  obtain ⟨b,safe⟩ := blockCount d L H (4*A+3) (by omega)
  refine ⟨b+barrier d K+d+2,?_⟩
  intro p j n hp odd gt hj wide a
  let _ : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨s,full,inside⟩ := safe hp (by omega) hj (show p^(j+2) ≤ 2*n by omega) a
  have pre (r) (h : r ∈ s) : a ≤ r ∧ r < a+2*n := by
    obtain ⟨l,u,_⟩ := inside r h
    omega
  refine patternLoss (half s pre full) ?_
  apply gapMass (d:=d) hp.pos (2*A) L _ _ (fun t => 2*p^j*t)
    (fun r t => AllSigns v (angles p j d r L t))
  · intro r hr
    have ok := (inside r (mem_filter.mp hr).1).2.2
    have means := blockMean hp odd hj hd (by omega) pos (by omega) ok
    exact smooth p d hp.pos (angles p j d r L) (fun _ _ => unit _) means
  intro t ht r hr h
  obtain ⟨mem,e⟩ := mem_filter.mp hr
  obtain ⟨lo,hi,ok⟩ := inside r mem
  have up := Nat.mul_le_mul_left (2*p^j) ht
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
    by omega,markString hp (by omega) hj ok v h⟩,?_⟩
  rw [Nat.mul_assoc]
  omega

#print axioms half
#print axioms strings
end
end BCert.Sweep
