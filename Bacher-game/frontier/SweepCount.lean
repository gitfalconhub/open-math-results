import SweepAverage

/-! Turn pattern counts into a lower bound on the cost of the whole interval.
Each two-edge cell occurs in at most m complete windows. -/
namespace BCert.Sweep
open Finset
open scoped Classical
noncomputable section
variable {α β σ : Type} {A m n D R H : ℕ}

def places (n m : ℕ) := (range n).filter fun i => i+m≤n

theorem overlap (c : ℕ → ℕ) (m n : ℕ) :
    (∑ i ∈ places n m, ∑ j ∈ range m, c (i+j)) ≤ m*(∑ i ∈ range n,c i) := by
  rw [sum_comm,← show (∑ _ ∈ range m, ∑ i ∈ range n, c i) =
    m*(∑ i ∈ range n,c i) by simp]
  apply sum_le_sum
  intro j hj
  let shift := fun i => i+j
  have sub : (places n m).image shift ⊆ range n := by
    intro i hi
    obtain ⟨i,h,rfl⟩ := mem_image.mp hi
    have lo := (mem_filter.mp h).2
    have lt := mem_range.mp hj
    exact mem_range.mpr (by unfold shift;omega)
  have inj : Function.Injective shift := fun i k h => Nat.add_right_cancel h
  have le := sum_le_sum_of_subset_of_nonneg (f:=c) sub (fun _ _ _ => Nat.zero_le _)
  rwa [sum_image inj.injOn] at le

def frame (tag : ℕ → β) (marks : ℕ → α) (m i : ℕ) : β × (Fin m → α) :=
  (tag i,fun j => marks (i+j.val))

variable [Fintype α] [Fintype β]

def Frequent (A m n : ℕ) (tag : ℕ → β) (marks : ℕ → α) :=
  ∀ w, A*n ≤ (A+1)*Fintype.card (β × (Fin m → α)) *
    ((places n m).filter fun i => frame tag marks m i = w).card

theorem collected {X : Type} [Fintype X] [DecidableEq X] (s : Finset ℕ) (f : ℕ → X) (g : X → ℕ)
    (freq : ∀ w, A*n ≤ (A+1)*Fintype.card X * (s.filter fun i => f i=w).card) :
    A*n*(∑ w, g w) ≤ (A+1)*Fintype.card X * ∑ i ∈ s, g (f i) := by
  rw [← sum_fiberwise s f (fun i => g (f i)),mul_sum,mul_sum]
  apply sum_le_sum
  intro w _
  have eql : ∑ i ∈ s with f i=w, g (f i) =
      (s.filter fun i => f i=w).card * g w := by
    rw [← show (∑ i ∈ s with f i=w, g w) =
      (s.filter fun i => f i=w).card * g w by simp]
    exact sum_congr rfl (fun i hi => congrArg g (mem_filter.mp hi).2)
  rw [eql,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (freq w)

namespace Rule
variable {T : Rule α σ}

theorem margin (bal : T.Balance D R H) (start : β → σ) (m : ℕ) :
    Fintype.card (β × (Fin m → α)) * (R*m) ≤
      D*(∑ w : β × (Fin m → α), T.bill (start w.1) w.2) +
        Fintype.card (β × (Fin m → α)) * H := by
  rw [← show (∑ _ : β × (Fin m → α), R*m) =
    Fintype.card (β × (Fin m → α)) * (R*m) by simp,
    ← show (∑ _ : β × (Fin m → α), H) =
    Fintype.card (β × (Fin m → α)) * H by simp,
    mul_sum,← sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_le_sum
  intro b _
  simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (T.mean bal m (start b))

theorem amount [Nonempty α] [Nonempty β] (bal : T.Balance D R H)
    (start : β → σ) (tag : ℕ → β) (marks : ℕ → α) (c : ℕ → ℕ)
    (freq : Frequent A m n tag marks)
    (safe : ∀ i, i+m≤n → T.bill (start (tag i)) (fun j : Fin m => marks (i+j.val)) ≤
      ∑ j ∈ range m, c (i+j)) :
    A*n*(R*m) ≤ D*(A+1)*(m*(∑ i ∈ range n,c i)) + A*n*H := by
  let W := β × (Fin m → α)
  let size := Fintype.card W
  let g : W → ℕ := fun w => T.bill (start w.1) w.2
  have cap : (∑ i ∈ places n m, g (frame tag marks m i)) ≤ m*(∑ i ∈ range n,c i) :=
    (sum_le_sum (fun i h => safe i (mem_filter.mp h).2)).trans (overlap c m n)
  have lift : A*n*(∑ w, g w) ≤ (A+1)*size*(m*(∑ i ∈ range n,c i)) :=
    (collected (A:=A) (n:=n) (places n m) (frame tag marks m) g freq).trans (Nat.mul_le_mul_left _ cap)
  apply Nat.le_of_mul_le_mul_left _ (show 0<size from Fintype.card_pos)
  calc
    _ = A*n*(size*(R*m)) := by ring
    _ ≤ A*n*(D*(∑ w, g w)+size*H) := Nat.mul_le_mul_left _ (margin bal start m)
    _ = D*(A*n*(∑ w, g w))+size*(A*n*H) := by ring
    _ ≤ D*((A+1)*size*(m*(∑ i ∈ range n,c i)))+size*(A*n*H) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left D lift) _
    _ = _ := by ring

#print axioms margin
#print axioms amount
end Rule
end
end BCert.Sweep
