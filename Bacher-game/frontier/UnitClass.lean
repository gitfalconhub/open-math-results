import AlternatingStrip

/-!
Reduced odd residue classes for two simultaneous additions in Bacher's game.
The modulus stays odd. This keeps the parity requirement separate and lets
one impose a new condition at any odd index in the class.
-/
namespace BCert.Row12.UnitRows
variable {d k r : ℕ}

/-- Odd indices above a lower bound, in one reduced residue class. -/
structure Course where
  m : ℕ
  a : ℕ
  cut : ℕ
  positive : 0 < m
  odd : m%2=1
  unit : a.Coprime m

def Course.has (s : Course) (k : ℕ) : Prop :=
  s.cut < k ∧ k%2=1 ∧ k ≡ s.a [MOD s.m]

def Course.finer (t s : Course) : Prop :=
  s.m ∣ t.m ∧ t.a ≡ s.a [MOD s.m] ∧ s.cut ≤ t.cut

theorem Course.self (s : Course) : s.finer s := ⟨dvd_refl _,Nat.ModEq.rfl,le_rfl⟩

theorem Course.trans {s t u : Course} (ht : t.finer s) (hu : u.finer t) :
    u.finer s := ⟨dvd_trans ht.1 hu.1,
    (hu.2.1.of_dvd ht.1).trans ht.2.1,ht.2.2.trans hu.2.2⟩

theorem Course.inheritIndex {s t : Course} (ht : t.finer s) (h : t.has k) :
    s.has k :=
  ⟨lt_of_le_of_lt ht.2.2 h.1,h.2.1,(h.2.2.of_dvd ht.1).trans ht.2.1⟩

theorem Course.free {s : Course} (h : s.has k) : k.Coprime s.m :=
  h.2.2.gcd_eq.trans s.unit

/-- Every such course still has arbitrarily large indices. -/
theorem Course.above (s : Course) (b : ℕ) : ∃ k, b < k ∧ s.has k := by
  obtain ⟨z,hz,ho⟩ :=
    Nat.chineseRemainder (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr s.odd)) s.a 1
  let k:=z+s.m*2*(b+s.cut+1)
  have h : k ≡ z [MOD s.m*2] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have big := Nat.mul_le_mul_right (b+s.cut+1) (show 1 ≤ s.m*2 by have := s.positive;omega)
  refine ⟨k,by unfold k;omega,by unfold k;omega,?_,(h.of_mul_right _).trans hz⟩
  exact (h.of_mul_left s.m).trans ho

/-- This is the exact sample used by Progression.Probe. -/
def spot (d k r : ℕ) := r + 2*k*(d*k+1)

theorem spot_big (_pd : 0<d) (pk : 0<k) : k < spot d k r := by
  have h := Nat.mul_le_mul_left (2*k) (show 1≤d*k+1 by omega)
  unfold spot
  omega

theorem spot_late (pd : 0<d) (pk : 0<k) :
    T (2*(d*k)) ≤ 2*(d*spot d k r) := by
  have := crosses (Nat.mul_pos pd pk) (show d*k < d*k+1 by omega)
  rw [show d*spot d k r = d*r+2*(d*k)*(d*k+1) by unfold spot;ring]
  omega

/-- Refine without multiplying the common scale. Every later term is
    coprime to k and inherits the desired residue modulo 2k. -/
theorem fixResidue (s : Course) (hk : s.has k) (hr : r%2=1)
    (u : r.Coprime k) (b : ℕ) :
    ∃ t : Course, t.finer s ∧ ∀ y, t.has y →
      b<y ∧ k<y ∧ y.Coprime k ∧ y ≡ r [MOD 2*k] := by
  obtain ⟨z,hz,he⟩ := Nat.chineseRemainder (Course.free hk).symm s.a r
  have unit : z.Coprime (s.m*k) :=
    Nat.Coprime.mul_right (hz.gcd_eq.trans s.unit) (he.gcd_eq.trans u)
  let t : Course := ⟨s.m*k,z,s.cut+k+b,Nat.mul_pos s.positive (by have := hk.1;omega),
    by rw [Nat.mul_mod,s.odd,hk.2.1],unit⟩
  refine ⟨t,⟨dvd_mul_right _ _,hz,by change s.cut ≤ s.cut+k+b;omega⟩,?_⟩
  rintro y ⟨big,oy,ey⟩
  change s.cut+k+b<y at big
  have same : y ≡ r [MOD k] := (Nat.ModEq.of_mul_left s.m ey).trans he
  refine ⟨by omega,by omega,same.gcd_eq.trans u,?_⟩
  have cop := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hk.2.1)
  exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨oy.trans hr.symm,same⟩

#print axioms Course.above
#print axioms fixResidue
end BCert.Row12.UnitRows
