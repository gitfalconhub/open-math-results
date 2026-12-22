import LiftIndex
import SingleBook

/- A universal restriction on periods of the actual addition predicate.
   No restriction on the shape or number of starting piles. -/
namespace BCert.Single
open Multiset
variable {S : Set ℕ} {a x p : ℕ} {s : List ℕ}

/-- It suffices to have a single progression of fresh successes. -/
theorem progression_dvd (px : 0<x) (pa : 0<a) (ha : a ∈ S)
    (pass : ∀ k : ℕ, x+p*k ∉ S ∧ Good (insert (x+p*k) S)) :
    2*a ∣ 3*p := by
  obtain ⟨L,law⟩ := exists_game
  apply PairWindow.Fibers.progression (Z:=True) law pa px
  intro k
  apply iff_true_intro
  obtain ⟨fresh,g⟩ := pass k
  have ne : a ≠ x+p*k := by intro e;exact fresh (e ▸ ha)
  have t := g L law {a,x+p*k} (by simp) (by
    intro y hy
    change y ∈ ({a,x+p*k} : Finset ℕ) at hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact Set.mem_insert_of_mem _ ha
    exact Set.mem_insert _ _)
  rw [Finset.insert_val_of_notMem (by simpa using ne),Finset.singleton_val] at t
  exact t

theorem member_dvd (many : Unbounded s) (pa : 0<a) (ha : a ∈ s)
    (step : ∃ M : ℕ, ∀ x ≥ M, Extends s (x+p) ↔ Extends s x) :
    2*a ∣ 3*p := by
  obtain ⟨M,per⟩ := step
  obtain ⟨x,big,ok⟩ := many M
  apply progression_dvd (S:=members s) ok.1 pa ha
  intro k
  have hit := (repeatPeriod per x big.le k).mpr ok
  refine ⟨hit.2.1,?_⟩
  have e : insert (x+p*k) (members s)=members ((x+p*k)::s) := by
    ext y
    simp [members]
  rw [e]
  exact hit.2.2

theorem period_dvd (pos : ∀ a ∈ s, 0<a) (many : Unbounded s)
    (step : ∃ M : ℕ, ∀ x ≥ M, Extends s (x+p) ↔ Extends s x) :
    s.toFinset.lcm (fun a => 2*a) ∣ 3*p := by
  rw [Finset.lcm_dvd_iff]
  intro a ha
  have m := List.mem_toFinset.mp ha
  exact member_dvd many (pos a m) m step

theorem prime_to_three (pos : ∀ a ∈ s, 0<a) (avoid : ∀ a ∈ s, ¬3∣a) (many : Unbounded s)
    (step : ∃ M : ℕ, ∀ x ≥ M, Extends s (x+p) ↔ Extends s x) :
    s.toFinset.lcm (fun a => 2*a) ∣ p := by
  rw [Finset.lcm_dvd_iff]
  intro a ha
  have m := List.mem_toFinset.mp ha
  have cp : Nat.Coprime (2*a) 3 :=
    (by decide : Nat.Coprime 2 3).mul_left (Nat.prime_three.coprime_iff_not_dvd.mpr (avoid a m)).symm
  exact cp.dvd_of_dvd_mul_left (member_dvd many (pos a m) m step)

#print axioms progression_dvd
#print axioms member_dvd
#print axioms period_dvd
#print axioms prime_to_three
end BCert.Single
