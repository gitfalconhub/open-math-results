import ClassSimultaneous
import RouteBounds

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A sufficient condition using the earlier-window estimate.
A violating class needs only one witness. The interval, maximum
gap length, early cut, center and label can depend on the class. -/
open Window Row12 Row12.Progression RiseTransfer

def fails (L : Set Pos) (l : Label) (d x E : ℕ) :=
  let k := l.row x
  let b := Nat.gcd k (l.slope*d)
  let m := k/b
  5≤k ∧ ∃ r n h z : ℕ, 1≤r ∧ r+n < m ∧
    2*k+5≤z ∧ z ≤ stop k (b*r) ∧
    E * Track.high L k (b*r) (b*n) z + 2*m ≤ E*gaps L m r n h

variable {L : Set Pos} {l : Label} {d x E : ℕ}

theorem conflicts (law : IsPSet L) (ok : required L l d x E) :
    ¬fails L l d x E := by
  let k := l.row x
  let b := Nat.gcd k (l.slope*d)
  let m := k/b
  rintro ⟨hk,r,n,h,z,pr,fit,lo,hi,v⟩
  have pb : 0<b := Nat.gcd_pos_of_pos_left _ (by unfold k;omega)
  have row : b*m=k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k _)
  change r+n < m at fit
  have len := Nat.mul_lt_mul_of_pos_left (show n < m by omega) pb
  rw [row] at len
  have s := (Track.squeeze law hk (Nat.mul_pos pb pr) len lo hi).2
  have w := (ok hk).1.2 r n fit h
  exact (not_lt.mpr v) (lt_of_lt_of_le w (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ s) _))

def violates {ι : Type} (L : Set Pos) (labels : ι → Label) (d E a : ℕ) :=
  ∃ x, (cellAt d a).has x ∧ ∃ i, fails L (labels i) d x E

theorem sufficient {ι : Type} [Fintype ι] (law : IsPSet L) (labels : ι → Label)
    (E B : ℕ) (he : 0<E) (hb : 0<B)
    (disprove : ∀ M : ℕ, 0<M → ∃ d, 0<d ∧ M ∣ d ∧
        d ≤ B*number (violates L labels d E) d) : Family := by
  by_contra none
  obtain ⟨M,hm,f⟩ := simultaneous law none labels E B he hb
  obtain ⟨d,hd,dvd,many⟩ := disprove M hm
  obtain ⟨s,few,all⟩ := f d hd dvd
  have le : number (violates L labels d E) d ≤ number s d := by
    apply number_mono
    rintro j b ⟨y,u,i,no⟩
    exact byContradiction (fun v => conflicts law (all j b v y u i) no)
  exact (not_lt.mpr (many.trans (Nat.mul_le_mul_left B le))) few

#print axioms conflicts
#print axioms sufficient
end
end BCert.Cylinder
