import BlockProbability
import BlockMean
import BlockCount
import BlockMarks
import GapMass

/-!
Any specified string of even-inverse indicators has asymptotically
at least the fair-coin frequency, uniformly in the interval. No
independence assumption on the game answers is involved.
-/
namespace BCert.Box
open Finset
open scoped Classical
noncomputable section

variable {p j d n L H r t a : ℕ}

def patternSet (k a n : ℕ) (v : Fin L → Bool) :=
  (Ico a (a+n)).filter fun x => x+L ≤ a+n ∧
    ∀ i, (EvenInverse k (x+i.val) ↔ v i = true)

theorem markString [NeZero p] (hp : p.Prime) (gt : 2<p) (hj : 0<j)
    (safe : SafeBlock p d r L H) (v : Fin L → Bool)
    (ok : AllSigns v (angles p j d r L t)) (i : Fin L) :
    EvenInverse (p^(j*d+1)) (r+2*p^j*t+i.val) ↔ v i = true := by
  rw [Nat.add_right_comm]
  have sign := ok i
  unfold oriented angles at sign
  split at sign
  · rename_i e
    exact iff_of_true (singleHit hp gt hj (safe.1 i) sign) e
  rename_i e
  exact iff_of_false (negativeHit hp gt hj (safe.1 i) (neg_pos.mp sign)) e

theorem patternLoss {A n s z L : ℕ}
    (wide : (2*A+1)*n ≤ (2*A+1+1)*s)
    (hits : 2*A*s ≤ (2*A+1)*2^L*z) :
    A*n ≤ (A+1)*2^L*z := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*A+1)
  calc
    _ = A*((2*A+1)*n) := by ring
    _ ≤ A*((2*A+1+1)*s) := Nat.mul_le_mul_left _ wide
    _ = (A+1)*(2*A*s) := by ring
    _ ≤ (A+1)*((2*A+1)*2^L*z) := Nat.mul_le_mul_left _ hits
    _ = _ := by ring

set_option maxHeartbeats 750000 in
theorem patterns (A d : ℕ) (hd : 0 < d) (v : Fin L → Bool) (hl : 2 ≤ L) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ n → ∀ a : ℕ,
      A*n ≤ (A+1)*2^L*(patternSet (p^(j*d+1)) a n v).card := by
  obtain ⟨H,K,pos,smooth⟩ := boxProbability v hl (2*A)
  obtain ⟨b,safe⟩ := blockCount d L H (2*A+1) (by omega)
  refine ⟨b+barrier d K+d+2,?_⟩
  intro p j n hp odd gt hj wide a
  let _ : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨s,full,inside⟩ := safe hp (by omega) hj wide a
  refine patternLoss full ?_
  apply gapMass (d:=d) hp.pos (2*A) L s _ (fun t => 2*p^j*t)
    (fun r t => AllSigns v (angles p j d r L t))
  · intro r hr
    have ok := (inside r hr).2.2
    have means := blockMean hp odd hj hd (by omega) pos (by omega) ok
    exact smooth p d hp.pos (angles p j d r L) (fun _ _ => unit _) means
  intro t ht r hr h
  obtain ⟨lo,hi,ok⟩ := inside r hr
  have up := Nat.mul_le_mul_left (2*p^j) ht
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,by omega,
    markString hp (by omega) hj ok v h⟩

#print axioms markString
#print axioms patterns
end
end BCert.Box
