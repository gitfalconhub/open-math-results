import ClassPeak

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Two uses of the same bound. First a live child must lie in
the selected part of some exceptional class. Then that class
provides a new vertex for the infinite sequence. -/
variable {bad : Cell → Prop} {c : Cell} {E B t N d : ℕ}

theorem cheap (hd : 0<d) (ht : E*B≤t) (he : 0<E)
    (f : ℕ → Prop) (manyHits : d ≤ E * number f d)
    (base : ∀ j, j<d → capped bad (c.child d j) N (t+1))
    (few : ∀ j, j<d → f j → capped bad (c.child d j) N 1) :
    capped bad c N (t+1-B) := by
  have y : B≤t := (Nat.le_mul_of_pos_left _ he).trans ht
  apply discount hd f base few (by omega)
  have u := Nat.mul_le_mul_right (number f d) ht
  have a := Nat.mul_le_mul_right B manyHits
  rw [Nat.mul_comm d B,mul_right_comm E (number f d) B] at a
  have q := Nat.mul_le_mul_right d (show B≤t+1 by omega)
  rw [Nat.sub_mul,show t+1-1=t by omega]
  omega

theorem improve (hc : live bad c) (he : 0<E) :
    ∃ u, c.below u ∧ bad u ∧
       ∀ d : ℕ, 0<d → ∀ f : ℕ → Prop, d≤E*number f d →
         ∃ j, j<d ∧ f j ∧ live bad (u.child d j) := by
  obtain ⟨B,hB,y⟩ := hc
  have z := Nat.mul_pos he hB
  obtain ⟨a,t,ca,ht,no,lim⟩ := peak (rescale z y)
  obtain ⟨d,hd,freq⟩ := many no ht
  apply byContradiction
  intro h
  have l (j : ℕ) (hj : j<d) : a.below (a.child d j) := ⟨d,j,hj,rfl⟩
  have low : ∀ j, j<d → bad (a.child d j) →
      capped bad (a.child d j) (E*B*B) (t+1-B) := by
    intro j hj badj
    have none : ¬∀ m : ℕ, 0<m → ∀ f : ℕ → Prop, m≤E*number f m →
         ∃ i, i<m ∧ f i ∧ live bad ((a.child d j).child m i) :=
      fun w => h ⟨_,Cell.trans ca (l j hj),badj,w⟩
    simp only [not_forall] at none
    obtain ⟨m,hm,f,hf,g⟩ := none
    apply cheap hm ht he f hf
    · intro i hi
      exact lim _ (Cell.trans (l j hj) ⟨m,i,hi,rfl⟩)
    intro i hi fi
    apply byContradiction
    intro b
    exact g ⟨i,hi,fi,_,Nat.mul_pos z hB,b⟩
  apply no
  apply discount hd (fun j => bad (a.child d j)) (fun j hj => lim _ (l j hj)) low (by omega)
  have u : B≤t := (Nat.le_mul_of_pos_left _ he).trans ht
  rw [show t+1-(t+1-B)=B by omega,Nat.succ_mul]
  exact Nat.add_le_add_left freq _

#print axioms cheap
#print axioms improve
end
end BCert.Cylinder
