import SeventyCheck
import OddGoodExamples

/- Proper subsets and full tests for every fourth heap above 24. -/
namespace BCert.Seventy
open PartialCycle
variable {L : Set Pos} {n : ℕ}

theorem seed_good : Good (members [24,4,3]) :=
  (OddGood.Small.four (k:=1) (n:=24) (by decide) (by decide)).mpr (by decide)

private theorem certify {f : List ℕ → Option Bool} {cs : List (List ℕ)} {v : Bool}
    (ok : report f cs v = true)
    (h : ∀ c u, f c = some u → ((↑(n::c) : Pos) ∈ L ↔ u=true)) :
    (∀ c ∈ cs, (↑(n::c) : Pos) ∈ L) ↔ v=true := by
  cases v with
  | true =>
    simp only [report,if_true,List.all_eq_true,beq_iff_eq] at ok
    exact iff_of_true (fun c hc => (h c _ (ok c hc)).mpr rfl) rfl
  | false =>
    simp only [report,Bool.false_eq_true,if_false,List.any_eq_true,beq_iff_eq] at ok
    obtain ⟨c,hc,e⟩ := ok
    exact iff_of_false (fun all => Bool.noConfusion ((h c _ e).mp (all c hc))) (by decide)

private theorem late (n : ℕ) (hi : 3408 ≤ n) (law : IsPSet L)
    (c : List ℕ) (v : Bool) (h : lookup stableRows 48 c (n%48) = some v) :
    (↑(n::c) : Pos) ∈ L ↔ v=true := by
  apply PartialCycle.sound law base_ok tail_ok _ n c v rfl hi
  simpa only [lookup,value,Nat.mod_mod] using h

private theorem both (law : IsPSet L) (hi : 24 < n) :
    ((∀ c ∈ short, (↑(n::c) : Pos) ∈ L) ↔ n%48=0) ∧
    ((∀ c ∈ seed.sublists, (↑(n::c) : Pos) ∈ L) ↔ n%48=0 ∧ n≤3360) := by
  by_cases low : n < 3408
  · have h := List.all_eq_true.mp early_ok n (memRange hi low)
    simp only [before,Bool.and_eq_true] at h
    have F : ∀ c u, readAt baseRows c n = some u → ((↑(n::c) : Pos) ∈ L ↔ u=true) :=
      fun c u e => BCert.sound law base_ok _ n c u rfl e
    have S := certify h.1 F
    have R := certify h.2 F
    simp only [decide_eq_true_eq] at S R
    exact ⟨S,R.trans (by omega)⟩
  have h := List.all_eq_true.mp late_ok (n%48) (List.mem_range.mpr (by omega))
  simp only [after,Bool.and_eq_true] at h
  have S := certify h.1 (late n (by omega) law)
  have R := certify h.2 (late n (by omega) law)
  rw [decide_eq_true_eq] at S
  exact ⟨S,R.trans (iff_of_false (by decide) (by omega))⟩

/-- Exactly seventy larger additions, tested against all fifteen subsets. -/
theorem exact_four (hi : 24 < n) :
    Good (members [n,24,4,3]) ↔ n%48=0 ∧ n≤3360 := by
  obtain ⟨L,law⟩ := exists_game
  rw [extension_tests law [24,4,3] (by decide) (by simp;omega),
    and_iff_right seed_good]
  exact (both law hi).2

/-- All fourteen proper nonempty subsets are covered by the four triples. -/
def Proper (x : ℕ) : Prop := Good (members [24,4,3]) ∧
  Good (members [x,24,4]) ∧ Good (members [x,24,3]) ∧ Good (members [x,4,3])

private theorem sub {s : List ℕ} (h : members s ⊆ members [24,4,3]) :
    Good (members s) := fun L law U ne inc => seed_good L law U ne (Set.Subset.trans inc h)

theorem proper_iff (hi : 24 < n) : Proper n ↔ n%48=0 := by
  obtain ⟨L,law⟩ := exists_game
  have g : Good (members [24,4]) := sub (by simp [members,Set.subset_def])
  have h : Good (members [24,3]) := sub (by simp [members,Set.subset_def])
  have j : Good (members [4,3]) := sub (by simp [members,Set.subset_def])
  rw [Proper,and_iff_right seed_good,extension_tests law [24,4] (by decide) (by simp;omega),
    extension_tests law [24,3] (by decide) (by simp;omega),
    extension_tests law [4,3] (by decide) (by simp;omega),and_iff_right g,
    and_iff_right h,and_iff_right j,←(both law hi).1]
  rw [show [24,4].sublists = [[],[24],[4],[24,4]] from rfl,
      show [24,3].sublists = [[],[24],[3],[24,3]] from rfl,
      show [4,3].sublists = [[],[4],[3],[4,3]] from rfl]
  simp only [short,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  constructor
  · rintro ⟨⟨a,b,c,d⟩,⟨_,_,e,f⟩,_,_,_,g'⟩
    exact ⟨a,b,c,d,e,f,g'⟩
  rintro ⟨a,b,c,d,e,f,g'⟩
  exact ⟨⟨a,b,c,d⟩,⟨a,b,e,f⟩,a,c,e,g'⟩

/-- The first failure has a different response from the subsequent ones. -/
theorem reply (law : IsPSet L) (div : n%48=0) (big : 3408≤n) :
    (↑[(if n=3408 then n-3 else n-24),24,4,3] : Pos) ∈ L := by
  by_cases fix : n=3408
  · subst n
    exact (BCert.sound law base_ok _ 3405 seed true rfl replies.1).mpr rfl
  rw [if_neg fix]
  apply (late (n-24) (by omega) law seed true _).mpr rfl
  rw [show (n-24)%48=24 by omega]
  exact replies.2

#print axioms seed_good
#print axioms exact_four
#print axioms proper_iff
#print axioms reply
end BCert.Seventy
