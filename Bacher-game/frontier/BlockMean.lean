import BlockGrade

/-! A uniform mixed character estimate for every safe finite block. -/
namespace BCert.Box
open Finset
noncomputable section

private theorem charSum {k L : ℕ} [NeZero k] (s : Finset (Fin L)) (a : Fin L → ℤ)
    (y : Fin L → ZMod k) :
    (∏ i ∈ s, (ZMod.stdAddChar (y i) : ℂ) ^ (a i)) =
      ZMod.stdAddChar (∑ i ∈ s, (a i : ZMod k) * y i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, AddChar.map_zero_eq_one]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul,
      ← zsmul_eq_mul, AddChar.map_zsmul_eq_zpow, ih]

theorem blockFormula {L : ℕ} (a : Fin L → ℤ) (p j d r t : ℕ) [NeZero p] :
    character a (angles p j d r L t) =
      ZMod.stdAddChar (∑ i, (a i : ZMod (p^(j*d+1))) * recip p j d (r+i.val) t) :=
  charSum univ a (fun i => recip p j d (r+i.val) t)

theorem blockMean {p j d r L H K : ℕ} [NeZero p] (hp : p.Prime) (odd : p%2=1)
    (hj : 0 < j) (lo : 0 < d) (hi : d < p) (hK : 0 < K) (large : barrier d K < p)
    (safe : SafeBlock p d r L H) : BlockBounds p d H K (angles p j d r L) := by
  intro a ha hne
  obtain ⟨z,nz,kill,grade⟩ := blockGrade hp odd hj safe.1 (safe.2 a ha hne)
  have units : Units (p^(j*d+1)) p := fun x y => unitStep hp x y
  simp only [blockFormula]
  exact smallMean units lo hi grade nz kill hK large

#print axioms blockFormula
#print axioms blockMean
end
end BCert.Box
