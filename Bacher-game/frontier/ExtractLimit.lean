import ArityLimit
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

/-! A diagonal residue extraction from any infinite set, and the
reformulation of the unrestricted game problem using only tail tests. -/

namespace BCert.Residues
variable {S : Set ℕ}

private theorem shrink (U : {T : Set ℕ // T.Infinite}) (n : ℕ) :
    ∃ V : {T : Set ℕ // T.Infinite}, V.val ⊆ U.val ∧
      ∀ x ∈ V.val, ∀ y ∈ V.val, x ≡ y [MOD n+1] := by
  let R := fun i : Fin (n+1) => {x ∈ U.val | x % (n+1) = i.val}
  have exists_big : ∃ i, (R i).Infinite := by
    by_contra none
    have small (i : Fin (n+1)) : (R i).Finite := by
      by_contra bad
      exact none ⟨i,bad⟩
    apply U.property
    apply (Set.finite_iUnion small).subset
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x%(n+1),Nat.mod_lt _ (by omega)⟩,hx,rfl⟩
  obtain ⟨i,hi⟩ := exists_big
  exact ⟨⟨R i,hi⟩,fun _ h => h.1,fun _ h _ k => h.2.trans k.2.symm⟩

/-- Every infinite set has an accumulation point represented by
a compatible system of residues. No topology imports are needed. -/
theorem extract (h : S.Infinite) : ∃ ξ : Residues, Near ξ (fun x => x ∈ S) := by
  choose cut C using shrink
  let D : ℕ → {T : Set ℕ // T.Infinite} :=
    Nat.rec (motive := fun _ => {T : Set ℕ // T.Infinite}) ⟨S,h⟩ (fun n t => cut t n)
  have sub : Antitone (fun i => (D i).val) :=
    antitone_nat_of_succ_le (fun i => (C (D i) i).1)
  have same (m : ℕ) (hm : 0<m) : ∀ x ∈ (D m).val, ∀ y ∈ (D m).val, x ≡ y [MOD m] := by
    cases m with
    | zero => omega
    | succ n => exact (C (D n) n).2
  choose f H using fun i => (D i).property.nonempty
  let val := fun m => f m % m
  have compat (m n : ℕ) (pm : 0<m) (pn : 0<n) (d : m ∣ n) : val n ≡ val m [MOD m] := by
    have mm := same m pm (f n) (sub (Nat.le_of_dvd pn d) (H n)) (f m) (H m)
    exact ((Nat.mod_modEq _ n).of_dvd d).trans (mm.trans (Nat.mod_modEq _ m).symm)
  refine ⟨⟨val,fun m pm => Nat.mod_lt _ pm,compat⟩,?_⟩
  intro m pm B
  obtain ⟨x,hx,lt⟩ := Set.infinite_iff_exists_gt.mp (D m).property B
  exact ⟨x,lt,(same m pm x hx (f m) (H m)).trans (Nat.mod_modEq _ m).symm,
    sub (Nat.zero_le m) hx⟩

/-- For any collection of subset sizes, existence of an infinite family
is equivalent to the existence of a single phase and a nearby family
satisfying the tests on cores with one fewer element. -/
theorem existence_iff (K : ℕ → Prop) :
    (∃ S : Set ℕ, S.Infinite ∧ (∀ x ∈ S, 0<x) ∧ GoodAt K S) ↔
      ∃ ξ : Residues, ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧
        Near ξ (fun x => x ∈ S) ∧ TailAt ξ K S := by
  constructor
  · rintro ⟨S,I,pos,G⟩
    obtain ⟨ξ,hit⟩ := extract I
    obtain ⟨f,inc,pf,lim,_⟩ := select hit (fun _ _ => True)
      (fun _ => ⟨1,0,by decide,by simp⟩)
    have sub : Set.range f ⊆ S := by
      rintro _ ⟨i,rfl⟩
      exact (pf i).2
    have good : GoodAt K (Set.range f) := by
      intro L law U nn hu
      exact G L law U nn (hu.trans sub)
    refine ⟨ξ,(arity_limit_iff ξ K).mp ?_⟩
    exact ⟨f,inc,fun i => (pf i).1,lim,good⟩
  · rintro ⟨ξ,H⟩
    obtain ⟨f,inc,pf,_,G⟩ := (arity_limit_iff ξ K).mpr H
    refine ⟨Set.range f,Set.infinite_range_of_injective inc.injective,?_,G⟩
    rintro _ ⟨i,rfl⟩
    exact pf i

/-- Exact all-arities version in terms of BCert.Good. -/
theorem bacher_iff :
    (∃ S : Set ℕ, S.Infinite ∧ (∀ x ∈ S, 0<x) ∧ Good S) ↔
      ∃ ξ : Residues, ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧
        Near ξ (fun x => x ∈ S) ∧ TailAt ξ (fun _ => True) S := by
  simpa [GoodAt,Good] using existence_iff (fun _ => True)

#print axioms extract
#print axioms existence_iff
#print axioms bacher_iff
end BCert.Residues
