import ClassBoth

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! A single modulus and exception list apply to every affine row,
every interval and every maximum odd gap size simultaneously. -/
open Window Row12 Row12.Progression
variable {ι : Type} [Fintype ι] {L : Set Pos}
variable {l : Label} {E d a x : ℕ}

def more (L : Set Pos) (k b m E : ℕ) :=
  E*number (agree L b m) m < m ∧
  ∀ r n, 1≤r → r+n < m →
    E*changes (inversePair L m) r n <
      E*changes (Ends.atHeap L k) (b*r) (b*n) + 2*m

def required (L : Set Pos) (l : Label) (d x E : ℕ) :=
  let k := l.row x
  let b := Nat.gcd k (l.slope*d)
  let m := k/b
  let q := l.slope*d/b
  5≤k → pressure L k b m E ∧ (q%2=1 → more L k b m E)

theorem requirement (law : IsPSet L) (hx : (cellAt d a).has x)
    (seen : clear L l d a x (2*E)) : required L l d x E := by
  let k := l.row x
  let b := Nat.gcd k (l.slope*d)
  let m := k/b
  let q := l.slope*d/b
  have row : l.row x=b*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left k (l.slope*d))).symm
  have step : l.slope*d=b*q := (Nat.mul_div_cancel' (Nat.gcd_dvd_right k (l.slope*d))).symm
  have pk := l.large x
  have pos : 0<b := Nat.gcd_pos_of_pos_left _ (by unfold k; omega)
  have unit : m.Coprime q := Nat.coprime_div_gcd_div_gcd pos
  intro bound
  have hk : 5≤b*m := row ▸ bound
  have good (od : q%2=1) : E*number (agree L b m) m < m := by
    have z := opposite law hx seen hk row step od unit
    rw [Nat.mul_assoc] at z
    omega
  constructor
  · apply application row
    by_cases ev : q%2=0
    · have z := normalized law hx seen hk row step ev unit
      rw [Nat.mul_assoc] at z
      omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_left E
      (number_mono fun _ _ w => subset_agree w)) (good (by omega))
  intro od
  have z := good od
  refine ⟨z,?_⟩
  change ∀ r n, 1≤r → r+n < m →
    E*changes (inversePair L m) r n <
      E*changes (Ends.atHeap L (l.row x)) (b*r) (b*n) + 2*m
  intro r n lo fit
  have y := Nat.mul_le_mul_left E (agree_cost L b lo fit)
  rw [Nat.mul_add,mul_left_comm E 2] at y
  rw [row]
  omega

theorem simultaneous (law : IsPSet L) (none : ¬Family) (labels : ι → Label)
    (E B : ℕ) (he : 0<E) (hb : 0<B) :
    ∃ M, 0<M ∧ ∀ d, 0<d → M ∣ d → ∃ skip : ℕ → Prop,
      B*number skip d < d ∧ ∀ a, a<d → ¬skip a → ∀ x, (cellAt d a).has x →
        ∀ i, required L (labels i) d x E := by
  obtain ⟨M,hm,f⟩ := joint law none labels (2*E) B (by omega) hb
  refine ⟨M,hm,?_⟩
  intro d hd dvd
  obtain ⟨s,u,g⟩ := f d hd dvd
  exact ⟨s,u,fun j hj h y hy i => requirement law hy (g j hj h y hy i)⟩

#print axioms requirement
#print axioms simultaneous
end
end BCert.Cylinder
