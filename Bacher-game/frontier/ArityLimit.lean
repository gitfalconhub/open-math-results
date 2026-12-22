import PairLimit
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-! Lower the test size by one at a fixed compatible system of residues.
The only game-specific inputs are row_periodic and same_outcome. -/

namespace BCert.Residues
open Multiset
variable {ξ : Residues} {S : Set ℕ} {P Q K : ℕ → Prop}

theorem stable_and (p : Stable ξ P) (q : Stable ξ Q) :
    Stable ξ (fun x => P x ∧ Q x) := by
  obtain ⟨m,N,pm,F⟩ := p
  obtain ⟨n,B,pn,G⟩ := q
  have h := Nat.mul_pos pm pn
  refine ⟨m*n,N+B,h,?_⟩
  intro x lx c
  exact ⟨F x (by omega) (restrict c pm h (dvd_mul_right _ _)),
    G x (by omega) (restrict c pn h (dvd_mul_left _ _))⟩

theorem stable_finset {α : Type} (T : Finset α) (R : α → ℕ → Prop)
    (h : ∀ a ∈ T, Stable ξ (R a)) :
    Stable ξ (fun x => ∀ a ∈ T, R a x) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,0,by decide,by simp⟩
  | @insert a S fresh ih =>
    have p := h a (Finset.mem_insert_self _ _)
    have q := ih (fun _ m => h _ (Finset.mem_insert_of_mem m))
    simpa only [Finset.forall_mem_insert] using stable_and p q

/-- An eventually periodic row hit arbitrarily close to the given residues
must hold throughout some congruence neighborhood above threshold. -/
theorem stable_of_periodic (per : EventuallyPeriodic P) (near : Near ξ P) :
    Stable ξ P := by
  obtain ⟨N,d,hd,H⟩ := per
  refine ⟨d,N,hd,?_⟩
  intro x hx c
  obtain ⟨y,b,C,F⟩ := near d hd x
  obtain ⟨k,e⟩ := (Nat.modEq_iff_exists_eq_add b.le).mp (c.trans C.symm)
  rw [e] at F
  exact (repeatPeriod H x hx k).mp F

/-- K selects the cardinalities to be tested. -/
def GoodAt (K : ℕ → Prop) (S : Set ℕ) : Prop :=
  ∀ L : Set Pos, IsPSet L → ∀ U : Finset ℕ, U.Nonempty → (U : Set ℕ) ⊆ S →
    K U.card → U.val ∈ L

/-- A core with one less heap must pass the large-column test at ξ.
No actual outcome of the core itself is assumed here. -/
def TailAt (ξ : Residues) (K : ℕ → Prop) (S : Set ℕ) : Prop :=
  ∀ L : Set Pos, IsPSet L → ∀ c : Finset ℕ, (c : Set ℕ) ⊆ S →
    K (c.card+1) → Near ξ (fun x => x ::ₘ c.val ∈ L)

private theorem uniform_prefix {L : Set Pos} (law : IsPSet L) (pos : ∀ x ∈ S, 0<x)
    (tail : TailAt ξ K S) (b : ℕ) :
    Stable ξ (fun x => ∀ c ∈ (Finset.range (b+1)).powerset,
      (c : Set ℕ) ⊆ S → K (c.card+1) → x ::ₘ c.val ∈ L) := by
  apply stable_finset
  intro c _
  by_cases sub : (c : Set ℕ) ⊆ S
  · by_cases size : K (c.card+1)
    · have per : EventuallyPeriodic (fun x => x ::ₘ c.val ∈ L) := by
        have row := row_periodic law c.toList (fun x hx => pos x (sub (Finset.mem_toList.mp hx)))
        change EventuallyPeriodic (fun x => x ::ₘ (↑c.toList : Pos) ∈ L) at row
        simpa [Finset.toList] using row
      obtain ⟨m,N,hm,H⟩ := stable_of_periodic per (tail L law c sub size)
      exact ⟨m,N,hm,fun x hx r _ _ => H x hx r⟩
    exact ⟨1,0,by decide,fun _ _ _ _ h => (size h).elim⟩
  exact ⟨1,0,by decide,fun _ _ _ h => (sub h).elim⟩

/-- Thin a set of tail hits to an actual sequence passing all selected sizes. -/
theorem thin (pos : ∀ x ∈ S, 0<x) (near : Near ξ (fun x => x ∈ S)) (tail : TailAt ξ K S) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, f i ∈ S) ∧ Tends ξ f ∧ GoodAt K (Set.range f) := by
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨f,inc,inside,lim,H⟩ := select near _ (uniform_prefix law pos tail)
  refine ⟨f,inc,fun i => (inside i).2,lim,?_⟩
  intro L' law' U hn hu size
  obtain ⟨y,hy,top⟩ := U.exists_max_image id hn
  obtain ⟨j,rfl⟩ := hu hy
  obtain ⟨b,prev,R,_⟩ := H j
  let c := U.erase (f j)
  have sub : (c : Set ℕ) ⊆ S := by
    intro a ha
    obtain ⟨i,rfl⟩ := hu (Finset.mem_of_mem_erase ha)
    exact (inside i).2
  have small : c ∈ (Finset.range (b+1)).powerset := by
    apply Finset.mem_powerset.mpr
    intro a ha
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp ha
    obtain ⟨i,rfl⟩ := hu m
    have lt : f i < f j := lt_of_le_of_ne (top _ m) ne
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (prev i (inc.lt_iff_lt.mp lt)))
  have good := R c small sub (by rw [show c.card+1=U.card from Finset.card_erase_add_one hy]; exact size)
  rw [show (f j) ::ₘ c.val = U.val by
    rw [← Finset.insert_val_of_notMem (show f j ∉ c from Finset.notMem_erase _ _),
      Finset.insert_erase hy]] at good
  exact (same_outcome law law' _).mp good

theorem lift_tail {f : ℕ → ℕ} (inc : StrictMono f) (pf : ∀ i, 0<f i) (lim : Tends ξ f)
    (good : GoodAt K (Set.range f)) : TailAt ξ K (Set.range f) := by
  intro L law c sub size m pm B
  obtain ⟨N,C⟩ := lim m pm
  let j := N+B+c.sup id
  have big := strict_large inc pf j
  have fresh : f j ∉ c := by
    intro h
    have b : f j ≤ c.sup id := Finset.le_sup (f:=id) h
    dsimp [j] at b big
    omega
  have bound : B ≤ j := by dsimp [j];omega
  refine ⟨f j,lt_of_le_of_lt bound big,C j (by dsimp [j];omega),?_⟩
  change f j ::ₘ c.val ∈ L
  rw [← Finset.insert_val_of_notMem fresh]
  apply good L law _ (by simp) _ (by rw [Finset.card_insert_of_notMem fresh];exact size)
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|h
  · exact ⟨j,rfl⟩
  exact sub h

/-- The arity reduction is simultaneous for arbitrary collections of sizes. -/
theorem arity_limit_iff (ξ : Residues) (K : ℕ → Prop) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends ξ f ∧ GoodAt K (Set.range f)) ↔
    ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ Near ξ (fun x => x ∈ S) ∧ TailAt ξ K S := by
  constructor
  · rintro ⟨f,inc,pf,lim,G⟩
    refine ⟨Set.range f,?_,?_,lift_tail inc pf lim G⟩
    · rintro _ ⟨i,rfl⟩
      exact pf i
    intro m pm B
    obtain ⟨N,C⟩ := lim m pm
    exact ⟨f (N+B),lt_of_le_of_lt (Nat.le_add_left _ _) (strict_large inc pf _),
      C _ (Nat.le_add_right _ _),⟨_,rfl⟩⟩
  · rintro ⟨S,pos,near,T⟩
    obtain ⟨f,inc,F,lim,G⟩ := thin pos near T
    exact ⟨f,inc,fun i => pos _ (F i),lim,G⟩

theorem all_limit_iff (ξ : Residues) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends ξ f ∧ Good (Set.range f)) ↔
    ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ Near ξ (fun x => x ∈ S) ∧ TailAt ξ (fun _ => True) S := by
  simpa [GoodAt,Good] using arity_limit_iff ξ (fun _ => True)

#print axioms stable_of_periodic
#print axioms thin
#print axioms arity_limit_iff
#print axioms all_limit_iff
end BCert.Residues
