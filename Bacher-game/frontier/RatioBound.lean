import EvenRatio
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
namespace PairWindow
variable {L : Set Pos} {k r u v : ℕ} {S : Set ℕ}

/-- A fixed scale k allows us to factor out common powers of primes of the ratio. -/
def RatioStart (S : Set ℕ) (k r u : ℕ) : Prop :=
  u.Coprime (2*r) ∧ k*u ∈ S ∧ k*(r*u) ∈ S

private theorem is_odd_unit (c : u.Coprime (2*r)) : u%2=1 :=
  Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) c))

theorem normalized_ratio_test (law : IsPSet L) (good : PairwiseP S L)
    (hk : 0<k) (hr : 0<r) (er : r%2=0)
    (hu : RatioStart S k r u) (hv : RatioStart S k r v) (ne : u≠v) :
    ¬ (u / u.gcd v * (v / u.gcd v) ≡ 1 [MOD 2*r]) := by
  let g := Nat.gcd u v
  let x := u/g
  let y := v/g
  have ou := is_odd_unit hu.1
  have ov := is_odd_unit hv.1
  have hg : 0<g := Nat.gcd_pos_of_pos_left v (by omega)
  have ex : g*x=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have ey : g*y=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have ox := is_odd_unit (Nat.Coprime.of_dvd_left (show x ∣ u from ⟨g,by rw [Nat.mul_comm];exact ex.symm⟩) hu.1)
  have oy := is_odd_unit (Nat.Coprime.of_dvd_left (show y ∣ v from ⟨g,by rw [Nat.mul_comm];exact ey.symm⟩) hv.1)
  have inj : ∀ a b : ℕ, a≠b → k*a ≠ k*b := fun _ _ n h => n (Nat.eq_of_mul_eq_mul_left hk h)
  have eu : (r*u)%2=0 := by rw [Nat.mul_mod,er];simp
  have ev : (r*v)%2=0 := by rw [Nat.mul_mod,er];simp
  exact even_ratio_test law (Nat.mul_pos hk hg) hr er ox oy (Nat.coprime_div_gcd_div_gcd hg)
    (by rw [Nat.mul_assoc, Nat.mul_assoc k g y, ex, ey]
        exact good _ hu.2.1 _ hv.2.1 (inj _ _ ne))
    (by rw [Nat.mul_assoc, ex, Nat.mul_assoc, Nat.mul_left_comm g r, ey]
        exact good _ hu.2.1 _ hv.2.2 (inj _ _ (by omega)))
    (by rw [Nat.mul_assoc, ey, Nat.mul_assoc, Nat.mul_left_comm g r, ex]
        exact good _ hv.2.1 _ hu.2.2 (inj _ _ (by omega)))

private theorem small_squares (hr : 0<r) (er : r%2=0) (small : r∣12)
    (unit : u.Coprime (2*r)) : u*u ≡ 1 [MOD 2*r] := by
  have check : ∀ m : Fin 13, 0<m.val → m.val%2=0 → m.val ∣ 12 →
      ∀ x : Fin (2*m.val), x.val.Coprime (2*m.val) → x.val*x.val ≡ 1 [MOD 2*m.val] := by
    decide
  have le := Nat.le_of_dvd (by decide : 0<12) small
  have H := Nat.mod_modEq u (2*r)
  have a : (u%(2*r)).Coprime (2*r) := H.gcd_eq.trans unit.gcd_eq_one
  exact (H.mul H).symm.trans (check ⟨r,by omega⟩ hr er small
    ⟨u%(2*r),Nat.mod_lt _ (by omega)⟩ a)

/-- For r = 2,4,6,12, two different unit starts can never have the same
    residue modulo 2r. Hence at most 2,4,4,8 starts, respectively, at any scale. -/
theorem ratio_injective (law : IsPSet L) (good : PairwiseP S L)
    (hk : 0<k) (hr : 0<r) (er : r%2=0) (small : r∣12)
    (hu : RatioStart S k r u) (hv : RatioStart S k r v) (same : u ≡ v [MOD 2*r]) : u=v := by
  by_contra ne
  apply normalized_ratio_test law good hk hr er hu hv ne
  let g := Nat.gcd u v
  have cg : g.Coprime (2*r) := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left u v) hu.1
  have cu : (u/g).Coprime (2*r) := Nat.Coprime.of_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u v)) hu.1
  have eq : u/g ≡ v/g [MOD 2*r] := by
    apply Nat.ModEq.cancel_left_of_coprime cg.symm.gcd_eq_one
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left u v), Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)]
    exact same
  exact (eq.symm.mul_left (u/g)).trans (small_squares hr er small cu)

theorem ratio_finite (law : IsPSet L) (good : PairwiseP S L)
    (hk : 0<k) (hr : 0<r) (er : r%2=0) (small : r∣12) :
    {u | RatioStart S k r u}.Finite := by
  let f : ℕ → Fin (2*r) := fun a => ⟨a%(2*r), Nat.mod_lt _ (by omega)⟩
  have hi : Set.InjOn f {u | RatioStart S k r u} := by
    intro a ha b hb eq
    exact ratio_injective law good hk hr er small ha hb (congrArg Fin.val eq)
  exact Set.Finite.of_injOn (Set.mapsTo_univ _ _) hi Set.finite_univ

#print axioms ratio_injective
#print axioms ratio_finite
end PairWindow
