import AllSeeds
import PartialCycle

/- A reusable direct check of the hereditary property, for either answer.
   The game conventions and finite-subset approach are those of WordMoves,
   UniqueExtension and AllSeeds. -/
namespace BCert.Single
open Multiset

def test (b : Book) (s : List ℕ) (yes : Bool) : Bool :=
  if yes then s.sublists.all (fun t => decide (t=[]) || peek b t == some true)
  else s.sublists.any (fun t => decide (t≠[]) && peek b t == some false)

variable {s : List ℕ} {b : Book} {B : ℕ} {v : Bool}

theorem correct (hb : valid b B = true) (nd : s.Nodup) (ok : test b s v = true) :
    Good (members s) ↔ v=true := by
  cases v with
  | false =>
    simp only [test,Bool.false_eq_true,if_false,List.any_eq_true,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq] at ok
    obtain ⟨t,m,ne,hit⟩ := ok
    obtain ⟨L,law⟩ := exists_game
    apply iff_of_false _ (by decide)
    intro g
    have lose := needed g nd (List.mem_sublists.mp m) ne L law
    exact Bool.noConfusion ((peek_sound law hb hit).mp lose)
  | true =>
    simp only [test,if_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    apply iff_of_true _ rfl
    intro L law U hn hu
    let t := s.filter fun x => decide (x ∈ U)
    have sub : t.Sublist s := List.filter_sublist
    have eq : (↑t : Pos)=U.val := by
      apply le_antisymm
      · rw [le_iff_subset (coe_nodup.mpr (nd.sublist sub))]
        intro x hx
        exact of_decide_eq_true (List.mem_filter.mp (mem_coe.mp hx)).2
      rw [le_iff_subset U.nodup]
      intro x hx
      exact mem_coe.mpr (List.mem_filter.mpr ⟨hu hx,decide_eq_true hx⟩)
    have ne : t ≠ [] := by
      intro e
      obtain ⟨x,hx⟩ := hn
      change x ∈ U.val at hx
      rw [←eq,e] at hx
      simp at hx
    rw [←eq]
    exact (peek_sound law hb ((ok t (List.mem_sublists.mpr sub)).resolve_left ne)).mpr rfl

def Extends (s : List ℕ) (n : ℕ) : Prop :=
  0 < n ∧ n ∉ s ∧ Good (members (n::s))

def Unbounded (s : List ℕ) : Prop :=
  ∀ N : ℕ, ∃ n > N, Extends s n

def ExactList (s xs : List ℕ) : Prop :=
  ∀ n, Extends s n ↔ n ∈ xs

theorem exact_bounded {xs : List ℕ} (e : ExactList s xs) : ¬Unbounded s := by
  intro many
  have bound (ys : List ℕ) (n : ℕ) (m : n ∈ ys) : n ≤ ys.sum := by
    induction ys with
    | nil => simp at m
    | cons y ys ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp m with rfl|h
      · omega
      have := ih h
      omega
  obtain ⟨n,gt,hit⟩ := many xs.sum
  have le := bound xs n ((e n).mp hit)
  omega

#print axioms correct
#print axioms exact_bounded
end BCert.Single
