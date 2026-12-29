import PinArithmetic
import PinBand

/-!
Failure of the infinite family forces arbitrarily many physically distinct
predecessor keys on one aligned progression of outer rows, at regular spacing
in the key index. The spacing is fixed before the number of keys is chosen.
-/
namespace BCert.Row12.Falling
open Progression Ends
variable {L : Set Pos} {k R D m b : ℕ}

/-- Index of the first final 10 in each four-cell test. -/
def site (R D i : ℕ) := R+D*i

structure PinGrid (L : Set Pos) (R D : ℕ) : Prop where
  start : 2≤R
  space : 4≤D
  even : ∀ i, site R D i % 2 = 0
  high : ∀ i, Probe L 1 (site R D i+2) (site R D i)

/-- One may prescribe any reduced odd course for the coindices. -/
theorem pin_grid (law : IsPSet L) (none : ¬Family) (c : UnitRows.Course) :
    ∃ R D, PinGrid L R D ∧ ∀ i, c.has (site R D i / 2 + 1) := by
  obtain ⟨t,sub,h⟩ := pin_class law none (by decide : 0<2) c
  obtain ⟨n,lo,first⟩ := t.above 2
  let f (i : ℕ) := n+t.m*2*i
  have row (i : ℕ) : t.has (f i) := by
    have e : f i ≡ n [MOD t.m*2] :=
      Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
    exact ⟨by unfold f;have := first.1;omega,
      Eq.trans (show f i%2=n%2 from e.of_mul_left t.m) first.2.1,(e.of_mul_right _).trans first.2.2⟩
  let R := 2*n-2
  let D := 4*t.m
  have eq (i : ℕ) : site R D i+2=2*f i := by
    unfold site R D f
    rw [show 4*t.m*i=2*(t.m*2*i) by ring]
    omega
  refine ⟨R,D,⟨by unfold R;omega,by unfold D;have := t.positive;omega,?_,?_⟩,?_⟩
  · intro i
    have := eq i
    omega
  · intro i
    have e := eq i
    rw [e]
    have p := h (f i) (row i) (by unfold f;omega)
    rwa [show 2*f i-2=site R D i by omega] at p
  intro i
  have := eq i
  rw [show site R D i/2+1=f i by omega]
  exact UnitRows.Course.inheritIndex sub (row i)

theorem PinGrid.sep (g : PinGrid L R D) {i j : ℕ} (h : i<j) :
    site R D i + 4 ≤ site R D j := by
  have up := Nat.mul_le_mul_left D (show i+1≤j from h)
  rw [Nat.mul_add,Nat.mul_one] at up
  have := g.space
  unfold site
  omega

def indexed (L : Set Pos) (k R D m : ℕ) :=
  ∃ f : Fin m → ℕ, Function.Injective f ∧
    ∀ i : Fin m, placed L k (site R D i) (f i) ∧ live L k (f i)

/-- An aligned finite stripe of length at most R+D*m uses at least m
    distinct preceding-row losing sites, with no unobserved input budget. -/
theorem PinGrid.apply (g : PinGrid L R D) (law : IsPSet L)
    (big : (2*site R D m+20)^2 ≤ 2*(k+1))
    (al : Aligned k (site R D m)) (tw : Twin L k (site R D m)) :
    indexed L k R D m := by
  have one (i : Fin m) : ∃ b, placed L k (site R D i) b := by
    have h := g.sep i.isLt
    have lo : 2 ≤ site R D i := le_trans g.start (Nat.le_add_right _ _)
    have ev := g.even i
    apply pin_final law lo _ (al _ (by omega) (by omega)) (g.high i)
    · intro t ht
      rw [edge,tw.1 _ (by omega) (by omega),tw.1 _ (by omega) (by omega)]
      omega
    refine le_trans ?_ big
    rw [sq,sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  let f (i : Fin m) := Classical.choose (one i)
  have atSite (i : Fin m) : placed L k (site R D i) (f i) := Classical.choose_spec (one i)
  refine ⟨f,?_,fun i => ⟨atSite i,(atSite i).real⟩⟩
  intro i j eq
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact ((atSite i).separated (atSite j) (g.sep a) eq).elim
  · exact Fin.ext a
  exact ((atSite j).separated (atSite i) (g.sep a) eq.symm).elim

def courseGrid (L : Set Pos) (R D m b : ℕ) : Prop :=
  ∃ q : Course, (∀ k, q.has k → b<k ∧ Aligned k (site R D m) ∧
      Twin L k (site R D m) ∧ indexed L k R D m) ∧
    ∀ u : ℕ, (∃ k>u, q.has k ∧ k.Prime) ∧ (∃ k>u, q.has k ∧ (k+2).Prime)

theorem PinGrid.course (g : PinGrid L R D) (law : IsPSet L) (none : ¬Family) (m b : ℕ) :
    courseGrid L R D m b := by
  obtain ⟨q,h,z⟩ := primeRows law none (site R D m) (b+(2*site R D m+20)^2)
  refine ⟨q,?_,z⟩
  intro k hk
  obtain ⟨big,al,tw⟩ := h k hk
  exact ⟨by omega,al,tw,g.apply law (by omega) al tw⟩

theorem regular_grid (law : IsPSet L) (none : ¬Family) :
    ∃ R D, PinGrid L R D ∧ ∀ m b, courseGrid L R D m b := by
  obtain ⟨R,D,g,_⟩ := pin_grid law none ⟨1,1,0,by decide,by decide,by decide⟩
  exact ⟨R,D,g,g.course law none⟩

#print axioms pin_grid
#print axioms PinGrid.sep
#print axioms PinGrid.apply
#print axioms PinGrid.course
#print axioms regular_grid
end BCert.Row12.Falling
