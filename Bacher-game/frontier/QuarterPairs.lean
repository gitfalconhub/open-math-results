import GeneralMass
import WideCount
import Quadrant

/-!
For every prescribed constant below one quarter, pairs of
consecutive even inverses have at least this density on every
sufficiently long interval in a family of powerful moduli.
-/
namespace BCert.Box
open Finset
open scoped Classical

private theorem combine {M n s z : ℕ}
    (full : (4*(2*M)+1)*n ≤ (4*(2*M)+1+1)*s)
    (mass : 2*M*s ≤ (4*(2*M)+1)*z) : M*n ≤ (4*M+1)*z := by
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 4*(2*M)+1)
  calc
    _ = M*((4*(2*M)+1)*n) := by ring
    _ ≤ M*((4*(2*M)+1+1)*s) := Nat.mul_le_mul_left _ full
    _ = (4*M+1)*(2*M*s) := by ring
    _ ≤ (4*M+1)*((4*(2*M)+1)*z) := Nat.mul_le_mul_left _ mass
    _ = _ := by ring

set_option maxHeartbeats 700000 in
theorem quarterPairs (M d : ℕ) (hd : 0 < d) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ n → ∀ (a : ℕ) (z : Finset ℕ),
      (∀ r, a≤r → r<a+n →
        EvenInverse (p^(j*d+1)) r → EvenInverse (p^(j*d+1)) (r+1) → r ∈ z) →
      M*n ≤ (4*M+1)*z.card := by
  obtain ⟨H,K,pos,smooth⟩ := quadrant (2*M)
  obtain ⟨b,safe⟩ := wideCount d H (4*(2*M)+1) (by omega)
  refine ⟨b+barrier d K+d+2,?_⟩
  intro p j n hp odd gt hj wide a z includeHits
  let _ : NeZero p := ⟨hp.pos.ne'⟩
  obtain ⟨s,full,inside⟩ := safe hp (by omega) hj wide a
  refine combine full ?_
  apply numericMass (d:=d) hp.pos (2*M) s z (fun t => 2*p^j*t) (dual p j d)
  · intro r hr
    have ok := (inside r hr).2.2
    have means : Bounds p d H K (fun t => angleAt p j d r t) (fun t => angleAt p j d (r+1) t) := by
      intro u v l h e f nz
      exact pairRange hp odd hj hd (by omega) pos (by omega) ok.1 ok.2.1
        (ok.2.2 u v l h e f nz)
    have bound := smooth p d hp.pos (fun t => angleAt p j d r t) (fun t => angleAt p j d (r+1) t)
      (fun _ => unit _) (fun _ => unit _) means
    apply le_trans bound
    apply upper
    intro t _
    unfold dual
    split_ifs <;> simp
  intro t ht r hr h
  obtain ⟨lo,hi,ok⟩ := inside r hr
  have up := Nat.mul_le_mul_left (2*p^j) ht
  have both := dualRange hp (by omega) hj ok h
  exact includeHits _ (by omega) (by omega) both.1 both.2

#print axioms quarterPairs
end BCert.Box
