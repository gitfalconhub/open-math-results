import UniversalPairs
import Mathlib.Data.Nat.Pairing

/-! A fixed subset of the successful additions has the graph extension
property. The extension statement concerns pairs of heaps only. -/

namespace BCert

/-- In an induced graph on A, every prescription on a finite subset
of vertices has arbitrarily large witnesses in the same A. -/
def PairExtension (A : Set ℕ) : Prop :=
  ∀ T : Finset ℕ, (T : Set ℕ) ⊆ A → ∀ C : ℕ → Prop, ∀ N : ℕ,
    ∃ y ∈ A, N < y ∧ ∀ x ∈ T, x < y ∧
      ∀ L : Set Pos, IsPSet L → (PairWindow.pair x y ∈ L ↔ C x)

/-- A single set supports arbitrary finite extension requests, even if
the requests are made after the set of vertices is fixed. -/
theorem UniversalPairs.extension {P : ℕ → Prop} (G : UniversalPairs P) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ x ∈ A, 0<x ∧ P x) ∧ PairExtension A := by
  classical
  obtain ⟨code,inj⟩ := Countable.exists_injective_nat (Finset ℕ)
  let E := fun i j : ℕ => ∃ U : Finset ℕ, code U = (Nat.unpair j).1 ∧ i ∈ U
  obtain ⟨g,hg,H⟩ := G
  obtain ⟨f,M,Q,K⟩ := H E id
  let v := fun i => g*f i
  have large (i : ℕ) : i < v i := (Q i).2.2.1
  have mono : StrictMono v := fun _ _ ij => Nat.mul_lt_mul_of_pos_left (M ij) hg
  refine ⟨Set.range v,Set.infinite_range_of_injective mono.injective,?_,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨lt_of_le_of_lt (Nat.zero_le i) (large i),(Q i).2.2.2⟩
  intro T inc C N
  let B := T.sup id
  let U := (Finset.range B).filter (fun i => C (v i))
  let j := Nat.pair (code U) (N+B+1)
  have bound : N+B+1 ≤ j := Nat.right_le_pair _ _
  have lj := large j
  refine ⟨v j,⟨j,rfl⟩,by omega,?_⟩
  intro x hx
  have xb : x ≤ B := Finset.le_sup (f:=id) hx
  obtain ⟨i,rfl⟩ := inc hx
  have li := large i
  have ib : i<B := by omega
  refine ⟨by omega,?_⟩
  intro L law
  change PairWindow.pair (g*f i) (g*f j) ∈ L ↔ _
  rw [K L law i j (by omega)]
  unfold E j
  rw [Nat.unpair_pair]
  constructor
  · rintro ⟨W,hw,mem⟩
    have eq : W=U := inj hw
    subst W
    exact (Finset.mem_filter.mp mem).2
  · intro c
    exact ⟨U,rfl,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ib,c⟩⟩

theorem extension_subset (s : Finset ℕ) (pos : ∀ a ∈ s, 0<a)
    (many : {x | Good (insert x (s : Set ℕ))}.Infinite) :
    ∃ A : Set ℕ, A.Infinite ∧
      (∀ x ∈ A, 0<x ∧ x ∉ s ∧ Good (insert x (s : Set ℕ))) ∧ PairExtension A :=
  ((universal_extensions_iff s pos).mp many).extension

#print axioms UniversalPairs.extension
#print axioms extension_subset

end BCert
