import TableProof
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/- The query is for all positive additions, with every nonempty finite subset tested.
   Only the closed Boolean computations use native_decide. -/
namespace BCert
open Multiset
set_option maxHeartbeats 1000000

def seed : List ℕ := [72,12,2,1]
def Good (S : Set ℕ) : Prop :=
  ∀ L : Set Pos, IsPSet L → ∀ U : Finset ℕ, U.Nonempty → (U : Set ℕ) ⊆ S → U.val ∈ L

private def loses (s : Pos) : Prop :=
  ∀ t : Pos, (h : Move s t) → ¬ loses t
termination_by s.sum
decreasing_by exact decreases h

theorem exists_game : ∃ L : Set Pos, IsPSet L := by
  exact ⟨{p | loses p},fun p => iff_of_eq (loses.eq_1 p)⟩

def testSmall (x : ℕ) : Bool :=
  if x=0 ∨ x ∈ seed ∨ x=96 then true
  else (x::seed).sublists.any (fun t => decide (t ≠ []) && peek table t == some false)

def testLarge (x : ℕ) : Bool :=
  seed.sublists.any (fun c => ready table boundary 144 (c,0) &&
    readAt table c x == some false)

theorem small_ok : ((List.range boundary).all testSmall) = true := by native_decide
theorem large_ok : ((List.range' boundary 144).all testLarge) = true := by native_decide
theorem pass_ok : ((96::seed).sublists.all fun t => decide (t=[]) || peek table t == some true) = true := by
  native_decide

theorem forever (x : ℕ) (hx : boundary ≤ x) : testLarge x = true := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases ht : x < boundary+144
    · exact List.all_eq_true.mp large_ok x (memRange hx ht)
    let y := x-144
    have hy : boundary ≤ y := by dsimp [y];omega
    have e : y+144=x := by dsimp [y];omega
    have old := ih y (by omega) hy
    simp only [testLarge,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at old ⊢
    obtain ⟨c,m,rc,hc⟩ := old
    have he : readAt table c (y+144) = readAt table c y := by
      simpa only [sample,Nat.sub_zero] using shiftSample (x:=y) (e:=(c,0)) rc hy
    exact ⟨c,m,rc,by rw [← e,he,hc]⟩

def members (l : List ℕ) : Set ℕ := {t | t ∈ l}

theorem needed {s t : List ℕ} (good : Good (members s)) (nd : s.Nodup)
    (sub : t.Sublist s) (ne : t ≠ []) (L : Set Pos) (law : IsPSet L) :
    (↑t : Pos) ∈ L := by
  let U : Finset ℕ := ⟨↑t, coe_nodup.mpr (nd.sublist sub)⟩
  have hn : U.Nonempty := by
    obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil ne
    exact ⟨x,mem_coe.mpr (by simp)⟩
  exact good L law U hn (fun _ h => sub.subset (mem_coe.mp h))

theorem good96 : Good (members (96::seed)) := by
  intro L law U hn hU
  let t := (96::seed).filter fun x => decide (x ∈ U)
  have sub : t.Sublist (96::seed) := List.filter_sublist
  have nd : t.Nodup := List.Nodup.sublist sub (by decide)
  have eq : (↑t : Pos) = U.val := by
    apply le_antisymm
    · rw [le_iff_subset (coe_nodup.mpr nd)]
      intro x h
      exact of_decide_eq_true (List.mem_filter.mp (mem_coe.mp h)).2
    · rw [le_iff_subset U.nodup]
      intro x h
      exact mem_coe.mpr (List.mem_filter.mpr ⟨hU h,decide_eq_true h⟩)
  have ne : t ≠ [] := by
    intro he
    obtain ⟨x,hx⟩ := hn
    change x ∈ U.val at hx
    rw [←eq,he] at hx
    simp at hx
  have ok := List.all_eq_true.mp pass_ok t (List.mem_sublists.mpr sub)
  simp [ne] at ok
  rw [←eq]
  exact (peek_sound law table_valid ok).mpr rfl

theorem extension (x : ℕ) (pos : 0<x) (fresh : x ∉ seed) :
    Good (members (x::seed)) ↔ x=96 := by
  refine ⟨fun g => ?_, by rintro rfl;exact good96⟩
  by_contra no
  obtain ⟨L,law⟩ := exists_game
  have nd : (x::seed).Nodup := List.nodup_cons.mpr ⟨fresh,by decide⟩
  by_cases lt : x < boundary
  · have h := List.all_eq_true.mp small_ok x (List.mem_range.mpr lt)
    simp [testSmall,Nat.ne_of_gt pos,fresh,no,List.any_eq_true] at h
    obtain ⟨t,sub,ne,eq⟩ := h
    have win := needed g nd sub ne L law
    exact Bool.noConfusion ((peek_sound law table_valid eq).mp win)
  · have h := forever x (by omega)
    simp only [testLarge,List.any_eq_true,List.mem_sublists,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨c,sub,_,eq⟩ := h
    have win := needed g nd (sub.cons_cons x) (by simp) L law
    exact Bool.noConfusion ((sound law table_valid _ x c false rfl eq).mp win)

theorem bounded (S : Set ℕ) (pos : ∀ x ∈ S, 0 < x) (g : Good S)
    (inc : members seed ⊆ S) : S ⊆ members (96::seed) := by
  intro x hx
  by_cases h : x ∈ seed
  · exact List.mem_cons.mpr (.inr h)
  have sub : members (x::seed) ⊆ S := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | m
    · exact hx
    · exact inc m
  have gg : Good (members (x::seed)) := fun L l U hn hu => g L l U hn (Set.Subset.trans hu sub)
  exact List.mem_cons.mpr (.inl ((extension x (pos x hx) h).mp gg))

theorem no_infinite_extension (S : Set ℕ) (pos : ∀ x ∈ S, 0 < x) (g : Good S)
    (inc : members seed ⊆ S) : ¬S.Infinite := by
  have fin : (members (96::seed)).Finite := by
    apply (96::seed).toFinset.finite_toSet.subset
    exact fun _ m => List.mem_toFinset.mpr m
  exact fun h => h (fin.subset (bounded S pos g inc))

#print axioms extension
#print axioms no_infinite_extension
end BCert
