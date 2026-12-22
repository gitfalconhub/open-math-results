import Mathlib

/- A cyclic transfer lemma for even anchor a=2k. Coordinates represent
   r+ib modulo 4k. In the preceding row b−2k the same index names the
   same class for even i and the opposite class for odd i. -/

namespace BCert.RaySymbolic

variable {k l t : ℕ} {F G : ℕ → Prop}

def Segment (k l : ℕ) (F : ℕ → Prop) : Prop :=
  l < k ∧ ∀ j < k, F (2*j) ∧ ¬ F (2*j+1) ∧ ¬ F (2*(k+j)) ∧
    (F (2*(k+j)+1) ↔ j < l)

/-- The four rows of the three-option NOR recurrence, with the first
    implication restricted to the one option that is needed. -/
structure Link (k : ℕ) (F G : ℕ → Prop) : Prop where
  periodic : ∀ i, G (i+4*k) ↔ G i
  lowerEven : ∀ j < k, F (2*j) → ¬G (2*j)
  lowerOdd : ∀ j < k, G (2*j+1) ↔
    ¬F (2*(k+j)+1) ∧ ¬G (2*(k+j)+1) ∧ ¬G (2*j)
  upperEven : ∀ j < k, G (2*(k+j)) ↔
    ¬F (2*(k+j)) ∧ ¬G (2*j) ∧ ¬G (2*(k+j)-1)
  upperOdd : ∀ j < k, G (2*(k+j)+1) ↔
    ¬F (2*j+1) ∧ ¬G (2*j+1) ∧ ¬G (2*(k+j))

/-- Reading just before each upper even index produces a decreasing
    Boolean sequence. Its last and first values are opposite. -/
theorem crossing {P A : ℕ → Prop} (lk : l<k)
    (wrap : P 0 ↔ A (k-1))
    (low : ∀ j<k, A j ↔ l≤j ∧ ¬P (j+1))
    (high : ∀ j<k, P (j+1) ↔ ¬A j ∧ P j) :
    ∃ t, l≤t ∧ t<k ∧ (∀ j≤k, P j ↔ j≤t) ∧
      (∀ j<k, A j ↔ t≤j) := by
  classical
  have down (i j : ℕ) (ij : i≤j) (jk : j≤k) (pj : P j) : P i := by
    induction j with
    | zero => simpa [show i=0 by omega] using pj
    | succ j ih =>
      by_cases e : i=j+1
      · rwa [e]
      exact ih (by omega) (by omega) ((high j (by omega)).mp pj).2
  have ends : P 0 ↔ ¬ P k := by
    rw [wrap,low _ (by omega),show k-1+1=k by omega,and_iff_right (by omega : l≤k-1)]
  have no : ¬P k := fun h => ends.mp (down 0 k (by omega) le_rfl h) h
  have found : ∃ i, i<k ∧ ¬P (i+1) :=
    ⟨k-1,by omega,by rwa [show k-1+1=k by omega]⟩
  let t := Nat.find found
  have ht : t<k ∧ ¬P (t+1) := Nat.find_spec found
  have past (i : ℕ) (ik : i≤k) : P i ↔ i≤t := by
    constructor
    · intro hi
      by_contra h
      exact ht.2 (down (t+1) i (by omega) ik hi)
    · intro it
      by_cases e : i=0
      · exact e.symm ▸ ends.mpr no
      by_contra h
      have bad : i-1<k ∧ ¬P (i-1+1) := ⟨by omega,by rwa [show i-1+1=i by omega]⟩
      have le : t ≤ i-1 := Nat.find_min' found bad
      omega
  have atT : A t := by
    by_contra h
    exact ht.2 ((high _ ht.1).mpr ⟨h,(past t ht.1.le).mpr le_rfl⟩)
  have lt := ((low t ht.1).mp atT).1
  refine ⟨t,lt,ht.1,past,fun j hj => ?_⟩
  rw [low _ hj,past _ (by omega)]
  omega

theorem profile (old : Segment k l F) (step : Link k F G) :
    ∃ t, l≤t ∧ t<k ∧ ∀ j<k,
      ¬G (2*j) ∧ (G (2*j+1) ↔ t≤j) ∧
      (G (2*(k+j)) ↔ t<j) ∧ (G (2*(k+j)+1) ↔ j<t) := by
  let P := fun j => G (2*(k+j)-1)
  let A := fun j => G (2*j+1)
  have lk := old.1
  have even (j : ℕ) (hj : j<k) : ¬G (2*j) := step.lowerEven _ hj (old.2 j hj).1
  have edge (j : ℕ) : P (j+1) ↔ G (2*(k+j)+1) := by
    unfold P
    rw [show 2*(k+(j+1))-1=2*(k+j)+1 by omega]
  have low (j : ℕ) (hj : j<k) : A j ↔ l≤j ∧ ¬P (j+1) := by
    unfold A
    rw [step.lowerOdd j hj,(old.2 j hj).2.2.2,edge j,and_iff_left (even j hj),not_lt]
  have up (j : ℕ) (hj : j<k) : G (2*(k+j)) ↔ ¬P j := by
    rw [step.upperEven j hj,and_iff_right (old.2 j hj).2.2.1,and_iff_right (even j hj)]
  have high (j : ℕ) (hj : j<k) : P (j+1) ↔ ¬A j ∧ P j := by
    rw [edge j,step.upperOdd j hj,and_iff_right (old.2 j hj).2.1,up j hj,not_not]
  have wrap : P 0 ↔ A (k-1) := by
    unfold P A
    rw [show 2*(k+0)-1=2*(k-1)+1 by omega]
  obtain ⟨t,lt,tk,p,a⟩ := crossing lk wrap low high
  refine ⟨t,lt,tk,fun j hj => ⟨even j hj,a j hj,?_,?_⟩⟩
  · rw [up j hj,p _ hj.le,not_le]
  · rw [←edge j,p _ (by omega)]
    omega

/-- The output phase advances by 2t+1, and the optional part now has
    exactly k−1−t sites. The statement includes k=1, l=0. -/
theorem transfer (old : Segment k l F) (step : Link k F G) :
    ∃ t, l≤t ∧ t<k ∧ Segment k (k-1-t) (fun i => G (2*t+1+i)) := by
  obtain ⟨t,lt,tk,h⟩ := profile old step
  refine ⟨t,lt,tk,by omega,fun j hj => ⟨?_,?_,?_,?_⟩⟩
  all_goals dsimp only
  · by_cases e : t+j<k
    · rw [show 2*t+1+2*j=2*(t+j)+1 by omega]
      exact ((h _ e).2.1).mpr (by omega)
    rw [show 2*t+1+2*j=2*(k+(t+j-k))+1 by omega]
    exact ((h (t+j-k) (by omega)).2.2.2).mpr (by omega)
  · by_cases e : t+j+1<k
    · rw [show 2*t+1+(2*j+1)=2*(t+j+1) by omega]
      exact (h _ e).1
    rw [show 2*t+1+(2*j+1)=2*(k+(t+j+1-k)) by omega,
      (h (t+j+1-k) (by omega)).2.2.1]
    omega
  · by_cases e : t+j<k
    · rw [show 2*t+1+2*(k+j)=2*(k+(t+j))+1 by omega,(h _ e).2.2.2]
      omega
    rw [show 2*t+1+2*(k+j)=2*(t+j-k)+1+4*k by omega, step.periodic,
      (h (t+j-k) (by omega)).2.1]
    omega
  · by_cases e : t+j+1<k
    · rw [show 2*t+1+(2*(k+j)+1)=2*(k+(t+j+1)) by omega,(h _ e).2.2.1]
      omega
    rw [show 2*t+1+(2*(k+j)+1)=2*(t+j+1-k)+4*k by omega,step.periodic]
    exact iff_of_false (h (t+j+1-k) (by omega)).1 (by omega)

#print axioms transfer
end BCert.RaySymbolic
