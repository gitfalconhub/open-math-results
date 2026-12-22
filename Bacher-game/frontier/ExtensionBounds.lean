import ExtensionExamples
import SixteenAll
import CopyApplications

namespace BCert.Single.Examples
open Sixteen
variable {S : Set ℕ} {n : ℕ}

theorem only_eight : ExactList [17,4,2] [8] := by
  intro n
  by_cases pos : 0 < n
  · have q := results.1.2.1 n pos
    rw [show at17.seed=[17,4,2] from rfl] at q
    rw [q,Pattern.predicts]
    change ((if n < 9 then (256 : ℕ).testBit n else (0 : ℕ).testBit (n%1))=true ↔ _)
    split
    · interval_cases n <;> decide
    simp;omega
  simp [Extends,pos]
  omega

/-- The minimum of the largest member, over all nonempty positive
    starting sets with exactly one possible addition, is 17. -/
theorem lower (pos : ∀ x ∈ S, 0 < x) (one : ∃! n, ChoiceAt S n) :
    ∃ t ∈ S, 17 ≤ t := by
  by_contra! h
  obtain ⟨x,hit,unique⟩ := one
  have g := subset_good hit.2.2 (Set.subset_insert _ _)
  have width : Within S := fun t m => ⟨pos _ m,by have := h t m;omega⟩
  rcases every_start S width g with z|⟨_,one⟩|⟨_,two⟩|many
  · exact z.2 _ hit
  · have i := unique 64 ((one _).mpr (by decide))
    have j := unique 96 ((one _).mpr (by decide))
    omega
  · have i := unique 160 ((two _).mpr (by decide))
    have j := unique 192 ((two _).mpr (by decide))
    omega
  obtain ⟨y,gt,mem⟩ := many x
  exact gt.ne (unique _ mem).symm

theorem attained : Good (members [17,4,2]) ∧ (∃! n, ChoiceAt (members [17,4,2]) n) := by
  refine ⟨results.1.1,8,choices.mpr ((only_eight 8).mpr (by decide)),?_⟩
  intro n hn
  simpa using (only_eight n).mp (choices.mp hn)

theorem sixty : ExactList [83,4] early83 := by
  intro n
  by_cases p : 0 < n
  · have h := results.2.2.2.1 n p
    rw [show at83.seed=[83,4] from rfl] at h
    rw [h,Pattern.predicts]
    change ((if n < 617 then (mask early83).testBit n else (0 : ℕ).testBit (n%1))=true ↔ _)
    split
    · exact detail.2.2.2.2.1 n (List.mem_range.mpr (by omega))
    refine iff_of_false (by simp) ?_
    intro m
    have := detail.2.2.2.1 n m
    omega
  exact iff_of_false (fun t => p t.1) (fun m => p (detail.2.2.2.1 _ m).1)

theorem exact65 (pn : 0 < n) :
    Extends [65,4] n ↔ if n < 473 then n ∈ early65 else n%520 ∈ later65 := by
  have h := results.2.1.2.1 n pn
  rw [show at65.seed = [65,4] from rfl] at h
  rw [h,Pattern.predicts]
  obtain ⟨_,_,_,_,_,_,_,_,_,x,y,_⟩ := detail
  change ((if n < 473 then (mask early65).testBit n else (mask later65).testBit (n%520))=true ↔ _)
  by_cases lo : n < 473
  · rw [if_pos lo,if_pos lo];exact x n (List.mem_range.mpr lo)
  rw [if_neg lo,if_neg lo];exact y _ (List.mem_range.mpr (by omega))

theorem unbounded65 : Unbounded [65,4] := by
  intro m
  refine ⟨520*(m+1)+2,by omega,(exact65 (by omega)).mpr ?_⟩
  rw [if_neg (by omega)]
  rw [show (520*(m+1)+2)%520=2 by omega]
  decide

theorem tail65 (gt : 473 ≤ n) (hit : Extends [65,4] n) : n%8=2 := by
  have v := (exact65 (by omega)).mp hit
  rw [if_neg (by omega)] at v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,z,_⟩ := detail
  have := (z _ v).2
  omega

/-- An infinite list of individual additions coexists with a proof
    that no infinite good superset exists. -/
theorem bounded65 : Copies.Bounded (members [65,4]) := by
  intro T g sub
  obtain ⟨m,M⟩ := Two.anchor g (by decide : 0 < 4) (sub (by simp [members]))
  apply (Set.finite_Iic (m+473)).subset
  intro n hn
  change n ≤ m+473
  by_contra! high
  have e : Extends [65,4] n := by
    refine ⟨by omega,by simp;omega,subset_good g ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl|mem
    · exact hn
    exact sub mem
  have y := tail65 (by omega) e
  have := (M n (by omega) hn).mp (by omega)
  omega

theorem at_scale {d : ℕ} (pos : 0 < d) (g : Good S)
    (l : d*4 ∈ S) (h : d*65 ∈ S) :
    {x | d*x ∈ S}.Finite := by
  apply bounded65 _ (pull g pos)
  intro x hx
  simp [members] at hx
  rcases hx with rfl|rfl <;> assumption

#print axioms only_eight
#print axioms lower
#print axioms attained
#print axioms sixty
#print axioms exact65
#print axioms unbounded65
#print axioms tail65
#print axioms bounded65
#print axioms at_scale
end BCert.Single.Examples
