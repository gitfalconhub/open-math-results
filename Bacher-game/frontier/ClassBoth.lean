import ClassOpposite

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Keep the stronger complement conclusion when the normalized
step is odd. A single error bound on marks holds for both parities. -/
open Window Row12
open PairWindow (pair)
variable {L : Set Pos} {l : Label} {E d a x b q m : ℕ}

theorem opposite (law : IsPSet L) (hx : (cellAt d a).has x)
    (seen : clear L l d a x E) (hk : 5≤b*m)
    (row : l.row x=b*m) (step : l.slope*d=b*q)
    (od : q%2=1) (unit : m.Coprime q) :
    E*number (agree L b m) m < 2*m := by
  obtain ⟨i,h⟩ := hx
  have off : l.row a+(l.slope*d)*i=l.row x := by
    rw [h]; simp only [cellAt,Label.row]; ring
  rw [step,row] at off
  have pm : 0 < m := Nat.pos_of_mul_pos_left (show 0<b*m by omega)
  obtain ⟨u,st⟩ : b ∣ l.row a := by
    have z : b ∣ l.row a+b*q*i := by rw [off];exact dvd_mul_right _ _
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)).mp z
  have cp : (2*m).Coprime q :=
    Nat.Coprime.mul_left (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr od)).symm unit
  have hmul : 2*l.row x ∣ l.slope*d*(2*m) := by
    rw [step,row]
    exact ⟨q,by ring⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul_left E (twice law hk))
  rw [←cycle (by omega : 0<2*m) cp u (lifted L b m)]
  apply lt_of_le_of_lt _ (seen _ (by omega) hmul)
  apply Nat.mul_le_mul_left
  apply number_mono
  intro j _ v
  refine ⟨b*((u+q*j)%(2*m)),?_,by rw [row];exact v⟩
  have e : u+q*j ≡ (u+q*j)%(2*m) [MOD 2*m] := (Nat.mod_mod _ _).symm
  rw [show l.row (a+d*j)=b*(u+q*j) by
      rw [show l.row (a+d*j)=l.row a+(l.slope*d)*j by unfold Label.row;ring,step,st]
      ring,row,show 2*(b*m)=b*(2*m) by ring]
  exact Nat.ModEq.mul_left' b e

def inversePair (L : Set Pos) (m y : ℕ) := pair m y ∉ L

theorem agree_cost (L : Set Pos) (b : ℕ) {a n : ℕ} (lo : 1≤a) (fit : a+n < m) :
    changes (inversePair L m) a n ≤ changes (Ends.atHeap L (b*m)) (b*a) (b*n) +
      2*number (agree L b m) m := by
  let g := fun j => if 0<j then inversePair L m j else Ends.atHeap L (b*m) (b*j)
  have v : ∀ j, ¬agree L b m j → (g j ↔ Ends.atHeap L (b*m) (b*j)) := by
    intro j w
    unfold g
    split
    · rename_i p
      unfold inversePair
      have z : ¬(pair m j ∈ L ↔ Ends.atHeap L (b*m) (b*j)) := fun x => w ⟨p,x⟩
      by_cases y : pair m j ∈ L <;> simp_all
    exact Iff.rfl
  have eq : ∀ i, changes (inversePair L m) a i=changes g a i := by
    intro i
    unfold changes
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [total,total,ih]
      simp only [delta,g,if_pos (show 0<a+i by omega),if_pos (show 0<a+i+1 by omega)]
  rw [eq]
  exact repair (f:=Ends.atHeap L (b*m)) (b:=b) v fit

#print axioms opposite
#print axioms agree_cost
end
end BCert.Cylinder
