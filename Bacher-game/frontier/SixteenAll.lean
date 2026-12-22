import SixteenFamily
import TripleSupersets

/- The statement for arbitrary sets, including the empty set and seeds
   of all sizes. The restriction to 1 through 16 is on the starting set.
   There is no such restriction on any new member. -/
namespace BCert.Single.Sixteen

def Within (S : Set ℕ) : Prop := ∀ x ∈ S, 0 < x ∧ x ≤ 16

def ChoiceAt (S : Set ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n ∉ S ∧ Good (insert n S)

def InfiniteChoices (S : Set ℕ) : Prop :=
  ∀ m : ℕ, ∃ n > m, ChoiceAt S n

variable {S : Set ℕ} {s : List ℕ}

theorem to_list (h : Within S) : ∃ t : List ℕ, t.Pairwise (· > ·) ∧ S=members t := by
  classical
  let v : List ℕ := [16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]
  let t := v.filter (fun i => decide (i ∈ S))
  have sub : t.Sublist v := List.filter_sublist
  refine ⟨t,(by decide : v.Pairwise (· > ·)).sublist sub,?_⟩
  ext i
  change i ∈ S ↔ i ∈ t
  rw [show t=v.filter (fun i => decide (i ∈ S)) from rfl,
    List.mem_filter,decide_eq_true_eq]
  have inside (hi : i ∈ S) : i ∈ v := by
    have := h i hi
    simp only [v,List.mem_cons,List.not_mem_nil,or_false]
    omega
  exact ⟨fun hi => ⟨inside hi,hi⟩,fun e => e.2⟩

theorem all_seeds (T : Set ℕ) :
    (Good T ∧ Within T) ↔ ∃ s ∈ seeds, T=members s := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨t,desc,rfl⟩ := to_list h
    obtain ⟨b,hb,ok⟩ := complete_list
    exact ⟨t,covers hb ok desc h g,rfl⟩
  rintro ⟨t,m,rfl⟩
  exact ⟨(listed m).1,(numbers.2.2.2.2.2.2.2.2.2.2.2.2 t m).2⟩

theorem choices {n : ℕ} : ChoiceAt (members s) n ↔ Extends s n := by
  have eq : insert n (members s)=members (n::s) := by ext; simp [members]
  rw [ChoiceAt,eq]
  rfl

theorem many_choices : InfiniteChoices (members s) ↔ Unbounded s := by
  simp only [InfiniteChoices,Unbounded,choices]

theorem every_start (T : Set ℕ) (h : Within T) (g : Good T) :
    ((∃ s ∈ closed, T=members s) ∧ ∀ n, ¬ChoiceAt T n) ∨
    (T=members [16,12,3] ∧ ∀ n, ChoiceAt T n ↔ n=64 ∨ n=96) ∨
    (T=members [16,12,5] ∧ ∀ n, ChoiceAt T n ↔ n=160 ∨ n=192) ∨
    InfiniteChoices T := by
  obtain ⟨s,m,rfl⟩ := (all_seeds T).mp ⟨g,h⟩
  by_cases cl : s ∈ closed
  · exact Or.inl ⟨⟨s,cl,rfl⟩,fun n t => (closed_rule cl).2 n (choices.mp t)⟩
  by_cases z : s=s3
  · subst s
    right;left
    refine ⟨rfl,fun n => ?_⟩
    rw [choices,three.2]
    simp
  by_cases k : s=s5
  · subst s
    right;right;left
    refine ⟨rfl,fun n => ?_⟩
    rw [choices,five.2]
    simp
  have a := (listed m).2
  rw [kind,if_neg cl,if_neg z,if_neg k] at a
  exact Or.inr (Or.inr (Or.inr (many_choices.mpr a)))

theorem first_nonempty (h : Within S) (ext : ∃ n, ChoiceAt S n) (fin : ¬InfiniteChoices S) :
    S=members [16,12,3] ∨ S=members [16,12,5] := by
  obtain ⟨n,v⟩ := ext
  have g : Good S := subset_good v.2.2 (Set.subset_insert _ _)
  rcases every_start S h g with closed|first|second|many
  · exact (closed.2 _ v).elim
  · exact Or.inl first.1
  · exact Or.inr second.1
  exact (fin many).elim

theorem below_sixteen (h : ∀ x ∈ S, 0 < x ∧ x < 16) (ext : ∃ n, ChoiceAt S n) :
    InfiniteChoices S := by
  by_contra ne
  have r : Within S := fun i m => ⟨(h i m).1,(h i m).2.le⟩
  have t : 16 ∈ S := by
    rcases first_nonempty r ext ne with e|e <;> rw [e] <;> simp [members]
  exact lt_irrefl 16 (h _ t).2

#print axioms all_seeds
#print axioms every_start
#print axioms first_nonempty
#print axioms below_sixteen
end BCert.Single.Sixteen
