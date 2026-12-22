import TripleConflict
import SingleFrontier

/- Supersets may use arbitrarily large positive numbers here. -/
namespace BCert.Single.Sixteen

def Includes (s : List ℕ) (S : Set ℕ) : Prop :=
  Good S ∧ members s ⊆ S ∧ ∀ x ∈ S, 0 < x

variable {S : Set ℕ} {s : List ℕ} {x y n : ℕ}

theorem included (h : Includes s S) (inS : n ∈ S) (out : n ∉ s) : Extends s n := by
  refine ⟨h.2.2 _ inS,out,subset_good h.1 ?_⟩
  intro t ht
  rcases List.mem_cons.mp ht with rfl|i
  · exact inS
  exact h.2.1 i

theorem maximal_closed (mem : s ∈ closed) (h : Includes s S) : S=members s := by
  refine Set.Subset.antisymm ?_ h.2.1
  intro n hn
  by_contra out
  exact (closed_rule mem).2 n (included h hn out)

theorem two_alternatives (base : Good (members s)) (pos : ∀ m ∈ s, 0 < m)
    (exactly : ExactList s [x,y]) (conflict : ¬ Good (members (x::y::s))) :
    Includes s S ↔ S=members s ∨ S=members (x::s) ∨ S=members (y::s) := by
  have add (m : ℕ) (hm : m ∈ [x,y]) : Includes s (members (m::s)) := by
    have a := (exactly m).mpr hm
    refine ⟨a.2.2,fun _ t => List.mem_cons.mpr (Or.inr t),?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|e
    · exact a.1
    exact pos _ e
  constructor
  · intro h
    have only (n : ℕ) (hn : n ∈ S) : n ∈ s ∨ n=x ∨ n=y := by
      by_cases i : n ∈ s
      · exact Or.inl i
      exact Or.inr (by simpa using (exactly n).mp (included h hn i))
    have excl (hx : x ∈ S) (hy : y ∈ S) : False := by
      apply conflict
      apply subset_good h.1
      intro m hm
      rcases List.mem_cons.mp hm with rfl|k
      · exact hx
      rcases List.mem_cons.mp k with rfl|l
      · exact hy
      exact h.2.1 l
    by_cases hx : x ∈ S
    · right;left
      apply Set.Subset.antisymm
      · intro n hn
        rcases only n hn with i|rfl|rfl
        · exact List.mem_cons.mpr (Or.inr i)
        · exact List.mem_cons_self
        exact (excl hx hn).elim
      intro n hn
      rcases List.mem_cons.mp hn with rfl|i
      · exact hx
      exact h.2.1 i
    by_cases hy : y ∈ S
    · right;right
      apply Set.Subset.antisymm
      · intro n hn
        rcases only n hn with i|rfl|rfl
        · exact List.mem_cons.mpr (Or.inr i)
        · exact (hx hn).elim
        exact List.mem_cons_self
      intro n hn
      rcases List.mem_cons.mp hn with rfl|i
      · exact hy
      exact h.2.1 i
    left
    refine Set.Subset.antisymm ?_ h.2.1
    intro n hn
    rcases only n hn with i|rfl|rfl
    · exact i
    · exact (hx hn).elim
    exact (hy hn).elim
  rintro (rfl|rfl|rfl)
  · exact ⟨base,Set.Subset.rfl,pos⟩
  · exact add x (by simp)
  exact add y (by simp)

theorem supersets_three (T : Set ℕ) :
    Includes [16,12,3] T ↔ T=members [16,12,3] ∨
      T=members [64,16,12,3] ∨ T=members [96,16,12,3] := by
  apply two_alternatives three.1 (by simp [s3]) three.2
  exact fun g => incompatible.1 (subset_good g (by simp [s3,members,Set.subset_def]))

theorem supersets_five (T : Set ℕ) :
    Includes [16,12,5] T ↔ T=members [16,12,5] ∨
      T=members [160,16,12,5] ∨ T=members [192,16,12,5] := by
  apply two_alternatives five.1 (by simp [s5]) five.2
  exact fun g => incompatible.2 (subset_good g (by simp [s5,members,Set.subset_def]))

/-- Adjoining the smallest member of the extra progression at scale four
    precludes every further addition. -/
theorem after_three (T : Set ℕ) (g : Good T) (p : ∀ x ∈ T, 0 < x)
    (a : 3 ∈ T) (b : 12 ∈ T) (c : 16 ∈ T) (d : 96 ∈ T) :
    T=members [96,16,12,3] := by
  have h : Includes [16,12,3] T := ⟨g,by simp [members,Set.subset_def,a,b,c],p⟩
  rcases (supersets_three T).mp h with rfl|rfl|ans
  · simp [members] at d
  · simp [members] at d
  exact ans

#print axioms maximal_closed
#print axioms two_alternatives
#print axioms supersets_three
#print axioms supersets_five
#print axioms after_three
end BCert.Single.Sixteen
