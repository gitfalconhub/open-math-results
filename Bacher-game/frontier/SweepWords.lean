import SweepOdd
import SweepCells

namespace BCert.Sweep
open Box Finset
open scoped Classical
noncomputable section
variable {m a k n : ℕ}

def expand (w : Fin m → Duo) (t : Fin (2*m)) : Bool :=
  let p := w ⟨t.val/2,by omega⟩
  if t.val%2=0 then p.1 else p.2

theorem locate (w : Fin m → Duo) (r : ℕ)
    (win : r ∈ alternate k (a+1) n (expand w)) :
    let i := (r-(a+1))/2
    r=a+1+2*i ∧ i ∈ places n m ∧
      frame ZeroTag (tests (EvenInverse k) a) m i = ((),w) := by
  obtain ⟨h,par⟩ := mem_filter.mp win
  obtain ⟨rng,hi,bits⟩ := mem_filter.mp h
  obtain ⟨l,u⟩ := mem_Ico.mp rng
  let i := (r-(a+1))/2
  have e : r=a+1+2*i := by unfold i;omega
  refine ⟨e,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,
    Prod.ext rfl ?_⟩
  change (fun j : Fin m => tests (EvenInverse k) a (i+j.val)) = w
  funext j
  have z := bits ⟨2*j.val,by omega⟩
  have d := bits ⟨2*j.val+1,by omega⟩
  simp only [expand,show 2*j.val%2=0 by omega,show (2*j.val+1)%2=1 by omega,
    show (2*j.val+1)/2=j.val by omega,show 2*j.val/2=j.val by omega,
    if_true,Fin.eta,one_ne_zero,if_false] at z d
  rw [show r+2*j.val=a+2*(i+j.val)+1 by omega] at z
  rw [show r+(2*j.val+1)=a+2*(i+j.val+1) by omega] at d
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa only [tests,bit,decide_eq_true_eq] using z
  apply Bool.eq_iff_iff.mpr
  simpa only [tests,bit,decide_eq_true_eq] using d

theorem injection (w : Fin m → Duo) :
    (alternate k (a+1) n (expand w)).card ≤
    ((places n m).filter fun i =>
      frame ZeroTag (tests (EvenInverse k) a) m i = ((),w)).card := by
  apply card_le_card_of_injOn (fun r => (r-(a+1))/2)
  · intro r h
    exact mem_filter.mpr (locate w r h).2
  intro r h t g eq
  exact (locate w r h).1.trans
    ((congrArg (fun i => a+1+2*i) eq).trans (locate w t g).1.symm)

theorem uniform (A d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → p%2=1 → B < p →
      0 < j → p^(j+2) ≤ n → ∀ a : ℕ,
      Frequent A m n ZeroTag (tests (EvenInverse (p^(j*d+1))) a) := by
  have all (w : Fin m → Duo) := strings A d hd (expand w) (by omega)
  choose b ok using all
  refine ⟨univ.sup b,?_⟩
  intro p j n hp odd gt hj wide a w
  obtain ⟨⟨⟩,w⟩ := w
  have big : b w < p := lt_of_le_of_lt (le_sup (mem_univ w)) gt
  have goal := ok w hp odd big hj wide (a+1)
  have card : Fintype.card (Unit × (Fin m → Duo))=2^(2*m) := by
    simp [Duo,pow_mul]
  rw [card]
  apply goal.trans
  apply Nat.mul_le_mul_left
  apply (injection w).trans
  apply card_le_card
  intro i hi
  simp only [mem_filter] at hi ⊢
  exact hi

#print axioms locate
#print axioms injection
#print axioms uniform
end
end BCert.Sweep
