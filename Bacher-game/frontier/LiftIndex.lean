import LiftOrder

/- A prime-order proof of Ho2ru's pair-progression obstruction,
   Left to Solve mo-401753, note 2625942. -/
namespace PairWindow.Fibers
variable {L : Set Pos} {a x p h : ℕ} {Z : Prop}

theorem transfer (law : IsPSet L) (pa : 0<a) (px : 0<x) (pp : 0<p)
    (constant : ∀ k : ℕ, pair a (x+p*k) ∈ L ↔ Z)
    (y : ℕ) (py : 0<y) (same : y ≡ x [MOD Nat.gcd p (2*a)]) :
    pair a y ∈ L ↔ Z := by
  obtain ⟨r,rp,ra⟩ := Nat.chineseRemainder' same.symm
  let z := r+p*(2*a)*x
  have gt : x ≤ z := by
    have := Nat.le_mul_of_pos_left x (Nat.mul_pos pp (by omega : 0<2*a))
    unfold z
    omega
  have zp : z ≡ x [MOD p] := by
    unfold z
    rw [Nat.mul_assoc p]
    exact (show r+p*(2*a*x) ≡ r [MOD p] from Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans rp
  have za : z ≡ y [MOD 2*a] := by
    unfold z
    rw [Nat.mul_comm p (2*a),Nat.mul_assoc (2*a)]
    exact (show r+2*a*(p*x) ≡ r [MOD 2*a] from Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans ra
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add gt).mp zp.symm
  rw [swap,pair_same law pa py (by omega) za.symm,swap,hk]
  exact constant k

theorem index (law : IsPSet L) (pa : 0<a) (px : 0<x) (dh : h ∣ 2*a)
    (same : ∀ y > 0, y ≡ x [MOD h] → (pair a y ∈ L ↔ Z)) :
    2*a ∣ 3*h := by
  obtain ⟨n,eq⟩ := dh
  have ph : 0<h := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.zero_mul] at eq;omega)
  have odd : n%2=1 := by
    by_contra even
    obtain ⟨z,ez⟩ := Nat.dvd_of_mod_eq_zero (by omega : n%2=0)
    rw [ez,Nat.mul_left_comm h 2] at eq
    have d : h ∣ a := ⟨z,by omega⟩
    have rel : x+a ≡ x [MOD h] := by simpa using d.modEq_zero_nat.add_left x
    have y := same (x+a) (by omega) rel
    rw [swap,subtract law _ _ px pa,swap,same x px Nat.ModEq.rfl] at y
    have no : ¬Z := fun z => y.mpr z z
    exact no (y.mp no)
  have eh : h%2=0 := by
    have e := congrArg (· % 2) eq
    rw [Nat.mul_mod h n,odd] at e
    omega
  obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero eh
  rw [hv,Nat.mul_assoc] at eq
  have e : a=v*n := by omega
  by_cases d : n ∣ 3
  · rw [eq,←Nat.mul_assoc 2 v n,hv,Nat.mul_comm 3 (2*v)]
    exact Nat.mul_dvd_mul_left _ d
  obtain ⟨q,small,c,ec⟩ := factor odd d
  have ew : a=(v*c)*q := by rw [e,ec];ring
  have pw : 0 < v*c := Nat.pos_of_ne_zero (by intro z;rw [z,Nat.zero_mul] at ew;omega)
  have dv : h ∣ 2*(v*c) := by rw [hv,←Nat.mul_assoc];exact dvd_mul_right _ _
  apply False.elim
  apply vary (Z:=Z) (r:=x) law small pw
  intro y py rel
  rw [←ew]
  exact same y py (rel.of_dvd dv)

/-- If the pair outcome is constant along a progression of positive
    second piles, its step times three is divisible by twice the first. -/
theorem progression (law : IsPSet L) (pa : 0<a) (px : 0<x)
    (constant : ∀ k : ℕ, pair a (x+p*k) ∈ L ↔ Z) :
    2*a ∣ 3*p := by
  by_cases pp : 0<p
  · have h := index law pa px (Nat.gcd_dvd_right p (2*a)) (transfer law pa px pp constant)
    exact dvd_trans h (Nat.mul_dvd_mul_left _ (Nat.gcd_dvd_left p _))
  simp [show p=0 by omega]

#print axioms transfer
#print axioms index
#print axioms progression
end PairWindow.Fibers
