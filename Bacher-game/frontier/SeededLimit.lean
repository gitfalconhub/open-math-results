import ExtractLimit

/-!
# Preserving a prescribed finite seed in the residue reduction

This extends the project’s PairLimit, ArityLimit and ExtractLimit reductions.
The prefix selection and maximum-element argument below adapt the proof of
BCert.Residues.thin. The game convention follows Sudharsan Rajendiran's
formalization of Roland Bacher's MathOverflow question 401753.
-/

namespace BCert.Residues
open Multiset

variable {ξ : Residues} {S : Set ℕ} {K : ℕ → Prop} {A : Finset ℕ}

/-- The full family need not have a chosen ordering or itself converge.
    Arbitrary congruence hits are enough to supply each finite core. -/
theorem tail_of_near (near : Near ξ (fun x => x ∈ S)) (good : GoodAt K S) :
    TailAt ξ K S := by
  intro L law c sub size m hm B
  obtain ⟨x,big,r,hx⟩ := near m hm (B+c.sup id)
  have fresh : x ∉ c := by
    intro h
    have b : x ≤ c.sup id := Finset.le_sup (f:=id) h
    omega
  refine ⟨x,by omega,r,?_⟩
  change x ::ₘ c.val ∈ L
  rw [←Finset.insert_val_of_notMem fresh]
  apply good L law _ (by simp) _ (by rw [Finset.card_insert_of_notMem fresh];exact size)
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|h
  · exact hx
  exact sub h

/-- Every fixed finite family of appropriate cores can be satisfied
    simultaneously, while going strictly above the seed. -/
private theorem prefix_with_seed {L : Set Pos} (law : IsPSet L)
    (pos : ∀ x ∈ S, 0<x) (tail : TailAt ξ K S) (A : Finset ℕ) (b : ℕ) :
    Stable ξ (fun x => A.sup id < x ∧ ∀ c ∈ (Finset.range (A.sup id+b+1)).powerset,
      (c : Set ℕ) ⊆ S → K (c.card+1) → x ::ₘ c.val ∈ L) := by
  apply stable_and
  · exact ⟨1,A.sup id+1,by decide,fun x h _ => h⟩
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

/-- Keep every seed element. Every selected new term is in the original
    reservoir S and strictly exceeds the seed. -/
theorem thin_with_seed (incA : (A : Set ℕ) ⊆ S) (base : GoodAt K (A : Set ℕ))
    (pos : ∀ x ∈ S, 0<x) (near : Near ξ (fun x => x ∈ S)) (tail : TailAt ξ K S) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, f i ∈ S) ∧ (∀ i, A.sup id < f i) ∧
      Tends ξ f ∧ GoodAt K ((A : Set ℕ) ∪ Set.range f) := by
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨f,inc,inside,lim,H⟩ := select near _ (prefix_with_seed law pos tail A)
  have large (i : ℕ) : A.sup id < f i := by
    obtain ⟨_,_,R,_⟩ := H i
    exact R.1
  refine ⟨f,inc,fun i => (inside i).2,large,lim,?_⟩
  intro L' law' U hn hu size
  obtain ⟨y,hy,top⟩ := U.exists_max_image id hn
  rcases hu hy with old | ⟨j,rfl⟩
  · have bound : y ≤ A.sup id := Finset.le_sup (f:=id) old
    apply base L' law' U hn _ size
    intro x hx
    rcases hu hx with ax | ⟨i,rfl⟩
    · exact ax
    have le : f i ≤ y := top _ hx
    exact ((large i).not_ge (le.trans bound)).elim
  obtain ⟨b,prev,R,_⟩ := H j
  let c := U.erase (f j)
  have sub : (c : Set ℕ) ⊆ S := by
    intro x hx
    rcases hu (Finset.mem_of_mem_erase hx) with ax | ⟨i,rfl⟩
    · exact incA ax
    exact (inside i).2
  have small : c ∈ (Finset.range (A.sup id+b+1)).powerset := by
    apply Finset.mem_powerset.mpr
    intro x hx
    obtain ⟨ne,m⟩ := Finset.mem_erase.mp hx
    apply Finset.mem_range.mpr
    rcases hu m with ax | ⟨i,rfl⟩
    · have le : x ≤ A.sup id := Finset.le_sup (f:=id) ax
      omega
    have lt : f i < f j := lt_of_le_of_ne (top _ m) ne
    have := prev i (inc.lt_iff_lt.mp lt)
    omega
  have good := R.2 c small sub (by rw [show c.card+1=U.card from Finset.card_erase_add_one hy]; exact size)
  rw [show (f j) ::ₘ c.val = U.val by
    rw [← Finset.insert_val_of_notMem (show f j ∉ c from Finset.notMem_erase _ _),
      Finset.insert_erase hy]] at good
  exact (same_outcome law law' _).mp good

#print axioms tail_of_near
#print axioms thin_with_seed
end BCert.Residues
