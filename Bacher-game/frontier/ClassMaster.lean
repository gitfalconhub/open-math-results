import ClassClique

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! One modulus works for all but a prescribed fraction of its
residue classes. Each multiple also works with its own exceptions.
A good residue class covers every center, without a size threshold. -/
variable {ι : Type} [Fintype ι] {R : Relation ι} {E : ℕ}

def cellAt (M a : ℕ) : Cell := ⟨a,M⟩

theorem master (no : ¬clique R) (he : 0<E) (B : ℕ) (hb : 0<B) :
    ∃ M, 0<M ∧ ∀ d, 0<d → M ∣ d → ∃ skip : ℕ → Prop,
      B*number skip d < d ∧ ∀ a, a<d → ¬skip a → ∀ x, (cellAt d a).has x →
      ∀ i : ι, ∀ h : ℕ, 0<h →
        E*number (fun j => link R i x ((cellAt d a).child h j)) h < h := by
  obtain ⟨M,hM,z⟩ := sparse no he B hb
  refine ⟨M,hM,?_⟩
  intro d hd dvd
  let skip (a : ℕ) := abundant R E (cellAt d a)
  refine ⟨skip,?_,?_⟩
  · simpa only [count,root,Cell.child,Nat.one_mul,Nat.zero_add,skip,cellAt] using z d hd dvd
  intro a _ no x hx i h v
  exact Nat.lt_of_not_ge (fun t => no ⟨x,hx,i,h,v,t⟩)

theorem number_mono {f g : ℕ → Prop} {m : ℕ}
    (h : ∀ j, j<m → f j → g j) : number f m ≤ number g m := by
  unfold number
  apply sum_le_sum
  intro j a
  by_cases b : f j
  · simp [b,h j (mem_range.mp a) b]
  simp [b]

#print axioms master
#print axioms number_mono
end
end BCert.Cylinder
