import JointCatalog
import JointPairTest
import JointTripleTest
import ScaleBlock
import Strategy

/- The unconditional conclusions, including the numerical certificates. -/
namespace BCert.Seventy
set_option maxHeartbeats 1200000

theorem evidence : Evidence := ⟨pair_table, four_blocks, two_blocks⟩

/-- Simultaneous addition of two of the seventy successful heaps. -/
theorem exact_pair {i j : ℕ} (pi : 0 < i) (lt : i < j) (hj : j ≤ 70) :
    Good (members [48*j,48*i,24,4,3]) ↔ (i,j) ∈ pairs :=
  joint_rule evidence pi lt hj

/-- The complete list of all positive good sets containing the seed. -/
theorem exact_catalog (S : Set ℕ) :
    (Good S ∧ (3 ∈ S ∧ 4 ∈ S ∧ 24 ∈ S) ∧ ∀ x ∈ S, 0 < x) ↔
      ∃ u ∈ catalog, S=(u : Set ℕ) :=
  catalog_rule evidence S

/-- Maximal among all positive good sets, with no upper bound on added heaps. -/
theorem exact_maximal (S : Set ℕ) :
    MaximalFamily S ↔ ∃ u ∈ terminals, S=(u : Set ℕ) :=
  maximal_rule evidence S

theorem at_most_five (S : Set ℕ) (good : Good S)
    (a : 3 ∈ S) (b : 4 ∈ S) (c : 24 ∈ S) (pos : ∀ x ∈ S, 0 < x) :
    ∃ u : Finset ℕ, S=(u : Set ℕ) ∧ u.card ≤ 5 := by
  obtain ⟨u,m,e⟩ := (exact_catalog S).mp ⟨good,⟨a,b,c⟩,pos⟩
  exact ⟨u,e,sizes.2.2.2.2.1 u m⟩

theorem example_five : Good (members [288,48,24,4,3]) :=
  (exact_pair (i:=1) (j:=6) (by decide) (by decide) (by decide)).mpr (by decide)

/- Restrictions inside arbitrary good sets. The condition on the
   multiples of d leaves every other residue outside this test. -/
def Copy (S : Set ℕ) (d : ℕ) : Prop :=
  d*3 ∈ S ∧ d*4 ∈ S ∧ d*24 ∈ S

theorem multiples {S : Set ℕ} {d : ℕ} (good : Good S) (pos : ∀ x ∈ S, 0 < x)
    (hd : 0 < d) (c : Copy S d) :
    ∃ u ∈ catalog, {x | d*x ∈ S} = (u : Set ℕ) ∧ u.card ≤ 5 := by
  have p : ∀ x ∈ {x | d*x ∈ S}, 0 < x := by
    intro x hx
    have h := pos (d*x) hx
    by_contra! e
    simp [Nat.eq_zero_of_le_zero e] at h
  obtain ⟨u,m,e⟩ := (exact_catalog _).mp ⟨pull good hd,c,p⟩
  exact ⟨u,m,e,sizes.2.2.2.2.1 u m⟩

theorem no_nested {S : Set ℕ} {d e : ℕ} (good : Good S) (hd : 0 < d)
    (a : Copy S d) (b : Copy S e) (lt : d < e) : ¬ d ∣ e := by
  rintro ⟨q,rfl⟩
  have big : 1 < q := Nat.lt_of_mul_lt_mul_left (by simpa using lt : d*1 < d*q)
  have v : ∀ n, 0 < n → d*n ∈ S → Allowed n :=
    fun _ pn h => filter good hd a.1 a.2.1 a.2.2 pn h
  have x : d*(q*3) ∈ S := by rw [← Nat.mul_assoc]; exact b.1
  have y : d*(q*4) ∈ S := by rw [← Nat.mul_assoc]; exact b.2.1
  have z : d*(q*24) ∈ S := by rw [← Nat.mul_assoc]; exact b.2.2
  have u := v _ (by omega : 0 < q*3) x
  have w := v _ (by omega : 0 < q*4) y
  have t := v _ (by omega : 0 < q*24) z
  unfold Allowed at u w t
  have only : q=48 ∨ q=96 := by omega
  have g : Good (members [q*4,q*3,24,4,3]) := by
    apply inside (pull good hd)
    simp [x,y,a.1,a.2.1,a.2.2]
  rcases only with rfl|rfl
  · exact (by decide : (3,4) ∉ pairs)
      ((exact_pair (i:=3) (j:=4) (by decide) (by decide) (by decide)).mp g)
  exact (by decide : (6,8) ∉ pairs)
    ((exact_pair (i:=6) (j:=8) (by decide) (by decide) (by decide)).mp g)

private theorem incompatible : ¬ Good (members [16,9]) := by
  obtain ⟨L,law⟩ := exists_game
  have h0 : Strategy.Loses [1] := Strategy.leaf _ rfl
  have h1 : Strategy.Loses [2,1] := Strategy.node1 _ 0 h0 rfl
  have h2 : Strategy.Loses [5,2] := Strategy.node1 _ 0 h1 rfl
  have h3 : Strategy.Loses [9,7] := Strategy.node1 _ 0 h2 rfl
  rw [Tests.two law (by decide : 9 < 16)]
  have step := PairWindow.subtract law 7 9 (by decide) (by decide)
  rw [PairWindow.swap 7 9] at step
  exact fun ok => (step.mp ok) (h3 L law)

theorem copies_disjoint {S : Set ℕ} {d e : ℕ} (good : Good S) (hd : 0 < d)
    (a : Copy S d) (b : Copy S e) (lt : d < e) :
    Disjoint (members [d*3,d*4,d*24]) (members [e*3,e*4,e*24]) := by
  have nd := no_nested good hd a b lt
  have n6 : e ≠ d*6 := fun h => nd ⟨6,h⟩
  have n8 : e ≠ d*8 := fun h => nd ⟨8,h⟩
  have eq : d*4 ≠ e*3 := by
    intro same
    have p : 0 < d/3 := by omega
    have left : d/3*9 ∈ S := by rw [show d/3*9=d*3 by omega]; exact a.1
    have right : d/3*16 ∈ S := by rw [show d/3*16=e*4 by omega]; exact b.2.1
    apply incompatible
    exact inside (pull good p) (by simp [left,right])
  rw [Set.disjoint_left]
  intro x h k
  simp [members] at h k
  omega

#print axioms multiples
#print axioms no_nested
#print axioms copies_disjoint

#print axioms evidence
#print axioms exact_pair
#print axioms exact_catalog
#print axioms exact_maximal
#print axioms at_most_five
#print axioms example_five
end BCert.Seventy
