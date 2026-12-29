import ClassSequence

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Extract one fixed label used infinitely often. -/

variable {ι : Type} [Fintype ι] {R : Relation ι} {E : ℕ}

theorem repeated (c : ℕ → ι) :
    ∃ (i : ι) (g : ℕ → ℕ), StrictMono g ∧ ∀ j, c (g j)=i := by
  have u : ∃ i, ∀ t, ∃ n, t<n ∧ c n=i := by
    apply byContradiction
    intro b
    have h : ∀ i, ∃ t, ∀ n, t<n → c n≠i := by
      intro i
      apply byContradiction
      intro a
      apply b
      refine ⟨i,?_⟩
      intro t
      apply byContradiction
      intro z
      exact a ⟨t,fun n k w => z ⟨n,k,w⟩⟩
    obtain ⟨f,v⟩ := Classical.axiomOfChoice h
    let n := univ.sup f+1
    have l : f (c n) ≤ univ.sup f := Finset.le_sup (mem_univ _)
    exact v (c n) n (Nat.lt_succ_of_le l) rfl
  obtain ⟨i,a⟩ := u
  obtain ⟨f,w⟩ := Classical.axiomOfChoice a
  let g (n : ℕ) := Nat.rec (motive:=fun _ => ℕ) (f 0) (fun _ t => f t) n
  refine ⟨i,g,strictMono_nat_of_lt_succ (fun j => (w (g j)).1),?_⟩
  intro j
  cases j with
  | zero => exact (w 0).2
  | succ j => exact (w (g j)).2

theorem select (he : 0<E) (g : live (abundant R E) root) : clique R := by
  obtain ⟨f,c,inc,e⟩ := sequence he g
  obtain ⟨i,z,m,q⟩ := repeated c
  refine ⟨i,fun j => f (z j),inc.comp m,?_⟩
  intro a b h
  rw [←q a]
  exact e _ _ (m h)

theorem sparse (no : ¬clique R) (he : 0<E) (B : ℕ) (hb : 0<B) :
    ∃ M, 0<M ∧ ∀ d, 0<d → M ∣ d → B*count (abundant R E) root d < d := by
  have h : capped (abundant R E) root (B+1) 1 := by
    apply byContradiction
    intro y
    exact no (select he ⟨B+1,by omega,y⟩)
  obtain ⟨M,p,l⟩ := h
  refine ⟨M,p,?_⟩
  intro d hd f
  have u := l d hd f
  rw [Nat.succ_mul,Nat.one_mul] at u
  by_cases t : count (abundant R E) root d = 0
  · simp [t,hd]
  omega

#print axioms repeated
#print axioms select
#print axioms sparse
end
end BCert.Cylinder
