import PrimePairGraph
import AllSeeds

/-!
Arbitrary pair patterns among individually successful additions.

The fixed-core periodicity behind this application appears in Wang's answer
to MO 401753 and in Toolbloxindex's recurrence. The all-subsets formulation
used here is BCert.extension_periodic_finset from AllSeeds.
-/

namespace BCert

/-- A single positive scale works for all countable labeled graphs and all
vertex-wise lower bounds. Edges prescribe losing two-heap positions. -/
def UniversalPairs (P : ℕ → Prop) : Prop :=
  ∃ g : ℕ, 0<g ∧ ∀ (E : ℕ → ℕ → Prop) (b : ℕ → ℕ),
    ∃ f : ℕ → ℕ, StrictMono f ∧
      (∀ i, (f i).Prime ∧ 2<f i ∧ b i<g*f i ∧ P (g*f i)) ∧
      ∀ L : Set Pos, IsPSet L → ∀ i j : ℕ, i<j →
        (PairWindow.pair (g*f i) (g*f j) ∈ L ↔ E i j)

/-- The reduced prime construction applies to every positive progression,
including those with non-coprime first term and step. -/
theorem progression_pairs {P : ℕ → Prop} {y V : ℕ} (hy : 0<y) (hV : 0<V)
    (ok : ∀ k, P (y+V*k)) : UniversalPairs P := by
  let g := y.gcd V
  let a := y/g
  let w := V/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left V hy
  have A : g*a=y := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have W : g*w=V := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hw : 0<w := Nat.pos_of_ne_zero (by
    intro h
    rw [h,mul_zero] at W
    omega)
  have ca : a.Coprime w := Nat.coprime_div_gcd_div_gcd hg
  refine ⟨g,hg,?_⟩
  intro E b
  obtain ⟨f,M,H,G⟩ := PairWindow.prime_pair_graph hw ca E (fun i => a+b i)
  refine ⟨f,M,?_,G g hg⟩
  intro i
  obtain ⟨p,t,_,l,R⟩ := H i
  have low : a+b i<f i := l
  have scale : f i ≤ g*f i := by
    simpa using Nat.mul_le_mul_right (f i) (show 1≤g from hg)
  refine ⟨p,t,lt_of_lt_of_le (lt_of_le_of_lt (Nat.le_add_left _ _) low) scale,?_⟩
  have af : a ≤ f i := le_trans (Nat.le_add_right _ _) low.le
  obtain ⟨k,K⟩ := (Nat.modEq_iff_exists_eq_add af).mp R.symm
  rw [K,Nat.mul_add,A,← Nat.mul_assoc,W]
  exact ok k

/-- Every infinite eventually periodic set realizes all pair patterns. -/
theorem universal_pairs_iff {P : ℕ → Prop} (per : EventuallyPeriodic P) :
    {x | P x}.Infinite ↔ UniversalPairs P := by
  constructor
  · intro I
    obtain ⟨N,V,hV,step⟩ := per
    obtain ⟨y,hit,large⟩ := I.exists_gt N
    exact progression_pairs (by omega : 0<y) hV
      (fun k => (repeatPeriod step y large.le k).mpr hit)
  · rintro ⟨g,_,G⟩
    rw [Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨f,_,H,_⟩ := G (fun _ _ => False) (fun _ => n)
    obtain ⟨_,_,l,h⟩ := H 0
    exact ⟨g*f 0,h,l⟩

/-- For each finite positive seed, infinitely many successful single
additions are equivalent to universality of the graph of pair outcomes
among fresh such additions. No assertion about three new heaps or the
joint extension by two new heaps is made. -/
theorem universal_extensions_iff (s : Finset ℕ) (pos : ∀ a ∈ s, 0<a) :
    {x | Good (insert x (s : Set ℕ))}.Infinite ↔
      UniversalPairs (fun x => x ∉ s ∧ Good (insert x (s : Set ℕ))) := by
  have per := extension_periodic_finset s pos
  rw [universal_pairs_iff per]
  constructor
  · rintro ⟨g,hg,G⟩
    refine ⟨g,hg,?_⟩
    intro E b
    obtain ⟨f,M,H,K⟩ := G E (fun i => b i+s.sup id)
    refine ⟨f,M,?_,K⟩
    intro i
    obtain ⟨p,t,l,h⟩ := H i
    have low : b i+s.sup id<g*f i := l
    refine ⟨p,t,by omega,?_,h⟩
    intro m
    have bound : g*f i ≤ s.sup id := Finset.le_sup (f:=id) m
    omega
  · rintro ⟨g,hg,G⟩
    refine ⟨g,hg,?_⟩
    intro E b
    obtain ⟨f,M,H,K⟩ := G E b
    refine ⟨f,M,?_,K⟩
    intro i
    obtain ⟨p,t,l,_,h⟩ := H i
    exact ⟨p,t,l,h⟩

#print axioms progression_pairs
#print axioms universal_pairs_iff
#print axioms universal_extensions_iff

end BCert
