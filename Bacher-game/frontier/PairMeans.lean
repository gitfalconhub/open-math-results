import MixGrade
import BoxBound

namespace BCert.Box
noncomputable section

variable {p j d r : ℕ} {a b : ℤ}

def angleAt (p j d r t : ℕ) [NeZero p] : ℂ :=
  (ZMod.stdAddChar (recip p j d r t) : ℂ)

theorem angle_formula (a b : ℤ) (p j d r t : ℕ) [NeZero p] :
    angleAt p j d r t ^ a * angleAt p j d (r+1) t ^ b =
    ZMod.stdAddChar ((a : ZMod (p^(j*d+1))) * recip p j d r t + (b : ZMod (p^(j*d+1))) * recip p j d (r+1) t) := by
  unfold angleAt
  rw [AddChar.map_add_eq_mul,← zsmul_eq_mul,← zsmul_eq_mul,
    AddChar.map_zsmul_eq_zpow,AddChar.map_zsmul_eq_zpow]

theorem pairMeans [NeZero p] (hp : p.Prime) (odd : p%2=1) (hj : 0 < j)
    (lo : 0 < d) (hi : d < p) (large : barrier d 2048 < p)
    (ok : ¬p ∣ r) (ok' : ¬p ∣ (r+1))
    (e : (a : ZMod p) * ((r : ZMod p)+1)^(d+1) + (b : ZMod p) * (r : ZMod p)^(d+1) ≠ 0) :
    ‖pool p d (fun t => angleAt p j d r t ^ a * angleAt p j d (r+1) t ^ b)‖ ≤
      (1:ℝ)/2048 := by
  let k := p^(j*d+1)
  obtain ⟨z,nz,kill,grade⟩ := mixedGrade hp odd hj ok ok' e
  have units : Units k p := fun x y => unitStep hp x y
  have m := smallMean units lo hi grade nz kill (by decide : 0<2048) large
  simp only [angle_formula]
  norm_num only [Nat.cast_ofNat] at m
  exact m

#print axioms angle_formula
#print axioms pairMeans
end
end BCert.Box
