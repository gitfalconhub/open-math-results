import GapSlide

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! At row j the two available supplies have indices j and j+1.
An available left supply is used first. This leaves the right one free
precisely when it exists and was unnecessary at j. -/
structure Chain where
  stock : Word
  want : Word

namespace Chain
def free (p : Chain) : Word
  | 0 => p.stock 0
  | j+1 => p.stock (j+1) ∧ (¬p.want j ∨ p.free j)

def extra (p : Chain) (j : Nat) :=
  p.want j ∧ ¬p.stock (j+1) ∧ ¬p.free j

def unused (p : Chain) (j : Nat) := p.free j ∧ ¬p.want j

variable (p : Chain) (j : Nat)

theorem local_count :
    bit (p.want j) + bit (p.free (j+1)) + bit (p.unused j) =
      bit (p.stock (j+1)) + bit (p.free j) + bit (p.extra j) := by
  rw [free]
  by_cases a : p.stock (j+1) <;> by_cases b : p.free j <;>
    by_cases c : p.want j <;> simp [extra,unused,bit,a,b,c]

theorem closed_iff :
    ¬p.free j ↔ ∃ a, a ≤ j ∧ ¬p.stock a ∧ ∀ u, a ≤ u → u < j → p.want u := by
  induction j with
  | zero => simp [free]
  | succ j ih =>
    rw [free]
    constructor
    · intro h
      by_cases ok : p.stock (j+1)
      · have w : p.want j := byContradiction fun bad => h ⟨ok,.inl bad⟩
        obtain ⟨a,le,no,path⟩ := ih.mp (fun z => h ⟨ok,.inr z⟩)
        refine ⟨a,by omega,no,fun u g l => ?_⟩
        by_cases e : u = j
        · exact e.symm ▸ w
        exact path u g (by omega)
      exact ⟨j+1,by omega,ok,fun _ a b => by omega⟩
    · rintro ⟨a,le,no,path⟩ ⟨good,f⟩
      have step : a ≤ j := by
        exact byContradiction fun h => no ((show j+1=a by omega) ▸ good)
      rcases f with f|f
      · exact f (path j step (by omega))
      exact ih.mpr ⟨a,step,no,fun u b c => path u b (by omega)⟩ f

theorem extra_iff :
    p.extra j ↔ ¬p.stock (j+1) ∧
      ∃ a, a ≤ j ∧ ¬p.stock a ∧ ∀ u, a ≤ u → u ≤ j → p.want u := by
  rw [extra,p.closed_iff]
  constructor
  · rintro ⟨w,n,a,le,no,t⟩
    refine ⟨n,a,le,no,fun u b c => ?_⟩
    by_cases e : u = j
    · exact e.symm ▸ w
    exact t u b (by omega)
  · rintro ⟨n,a,le,no,t⟩
    exact ⟨t j le (by omega),n,a,le,no,fun u b c => t u b (by omega)⟩

theorem full :
    total (fun u => bit (p.want u)) 0 j + bit (p.free j) +
      total (fun u => bit (p.unused u)) 0 j =
    total (fun u => bit (p.stock (u+1))) 0 j + bit (p.stock 0) +
      total (fun u => bit (p.extra u)) 0 j := by
  induction j with
  | zero => simp [total,free]
  | succ j ih =>
    simp only [total,Nat.zero_add]
    have e := p.local_count j
    omega

#print axioms local_count
#print axioms extra_iff
#print axioms full
end Chain
end
end BCert.GapCut
