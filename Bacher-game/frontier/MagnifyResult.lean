import MagnifyWin
import MagnifySmall
import ScaledTests

/-!
A good triple for which adjoining a unit after enlargement succeeds
at just two scales. The game is Bacher's multiset subtraction game.
-/
namespace BCert.Magnify
open Multiset
open PairWindow (pair)

variable {x a b : ℕ}

/-- The enlarged triple without 1 keeps all its guarantees. -/
theorem scaled (px : 0<x) : Good (members [9*x,4*x,2*x]) := by
  rw [Nat.mul_comm 9 x,Nat.mul_comm 4 x,Nat.mul_comm 2 x]
  exact (Tests.scale_three px (by decide : (2:ℕ)<4) (by decide : (4:ℕ)<9)).mpr original

private theorem plus_one {L : Set Pos} (law : IsPSet L) (ha : 1<a) (ab : a<b)
    (ea : a%2=0) (eb : b%2=0) (ok : pair b a ∈ L) :
    Good (members [b,a,1]) := by
  apply (Tests.three law ha ab).mpr
  refine ⟨?_,ok,?_,?_⟩
  · rw [PairWindow.swap]
    simpa using ratio law (by decide : 0<1) (by omega : 0<a) ea
  · rw [PairWindow.swap]
    simpa using ratio law (by decide : 0<1) (by omega : 0<b) eb
  · change R L a b
    rw [evenR law (by omega) (by omega) ea eb,PairWindow.swap]
    exact ok

private theorem restrictGood {U S : Set ℕ} (h : Good S) (sub : U ⊆ S) : Good U :=
  fun L law V ne inc => h L law V ne (fun _ hz => sub (inc hz))

/-- All fourteen nonempty proper subsets pass at every positive even scale. -/
theorem proper (px : 0<x) (hx : x%2=0) {U : Set ℕ}
    (inc : U ⊂ members [9*x,4*x,2*x,1]) : Good U := by
  obtain ⟨L,law⟩ := exists_game
  have ok := scaled px
  obtain ⟨i,j,k,_⟩ := (Tests.three law (by omega : 2*x < 4*x)
    (by omega : 4*x < 9*x)).mp ok
  have put : ∀ y ∈ U, y = 9*x ∨ y = 4*x ∨ y = 2*x ∨ y = 1 := by
    intro y hy
    have m : y ∈ [9*x,4*x,2*x,1] := inc.1 hy
    simpa using m
  by_cases h : 1∈U
  · by_cases h₂ : 2*x∈U
    · by_cases h₄ : 4*x∈U
      · have h₉ : 9*x∉U := by
          intro member
          apply inc.2
          intro y hy
          change y ∈ [9*x,4*x,2*x,1] at hy
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
          rcases hy with rfl|rfl|rfl|rfl <;> assumption
        apply restrictGood (plus_one law (by omega) (by omega) (by omega) (by omega) i)
        intro y hy
        change y∈[4*x,2*x,1]
        rcases put y hy with eq|eq|eq|eq
        · exact (h₉ (eq ▸ hy)).elim
        all_goals simp [eq]
      · apply restrictGood (plus_one law (by omega) (by omega) (by omega) (by omega) k)
        intro y hy
        change y∈[9*x,2*x,1]
        rcases put y hy with eq|eq|eq|eq
        · simp [eq]
        · exact (h₄ (eq ▸ hy)).elim
        all_goals simp [eq]
    · apply restrictGood (plus_one law (by omega) (by omega) (by omega) (by omega) j)
      intro y hy
      change y∈[9*x,4*x,1]
      rcases put y hy with eq|eq|eq|eq
      · simp [eq]
      · simp [eq]
      · exact (h₂ (eq ▸ hy)).elim
      · simp [eq]
  apply restrictGood ok
  intro y hy
  change y∈[9*x,4*x,2*x]
  rcases put y hy with eq|eq|eq|eq
  · simp [eq]
  · simp [eq]
  · simp [eq]
  exact (h (eq ▸ hy)).elim

theorem criterion (px : 0<x) :
    Good (members [9*x,4*x,2*x,1]) ↔ x=2 ∨ x=4 := by
  constructor
  · intro good
    have even : x%2=0 := by
      by_contra odd
      obtain ⟨L,law⟩ := exists_game
      have sub : Good (members [9*x,2*x,1]) :=
        Tests.subset_three good (by simp [members]) (by simp [members]) (by simp [members])
      have hit := ((Tests.three law (by omega : 1 < 2*x) (by omega : 2*x < 9*x)).mp sub).2.2.1
      rw [show 9*x=9*x-1+1 by omega,
          PairWindow.subtract law _ 1 (by omega) (by decide),PairWindow.swap] at hit
      apply hit
      simpa using ratio law (by decide : 0<1) (by omega : 0<9*x-1) (by omega)
    have small : x<6 := by
      by_contra bad
      exact blocked_set (by omega) even good
    omega
  · rintro (rfl|rfl)
    · exact doubleGood
    · exact fourGood

/-- There is even a fixed good triple that fails at every positive scale. -/
theorem no_scale :
    Good (members [27,12,6]) ∧
    ∀ y : ℕ, 0<y → ¬Good (members [27*y,12*y,6*y,1]) := by
  refine ⟨scaled (by decide : 0<3), ?_⟩
  intro y hy good
  have ok := (criterion (by omega : 0 < 3*y)).mp
    (by simpa only [← Nat.mul_assoc] using good)
  omega

#print axioms no_scale
#print axioms original
#print axioms scaled
#print axioms proper
#print axioms criterion
end BCert.Magnify
