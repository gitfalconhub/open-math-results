import CoreBox
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-!
A quantitative form of the finite-state argument in Yuanhongde Wang's
answer to MO 401753, using the fixed-pile recurrence also studied by
Toolbloxindex. Keep a finite family closed under all internal moves.
Records may be sampled with any positive stride.
-/
namespace BCert.CoreBox
open Multiset
variable {L : Set Pos} {S : Finset Pos} {M a b r : ℕ}

structure Closed (S : Finset Pos) (M : ℕ) : Prop where
  bounded : ∀ s ∈ S, ∀ j ∈ s, 0 < j ∧ j ≤ M
  internal : ∀ s ∈ S, ∀ t, Move s t → t ∈ S

private theorem column (law : IsPSet L) (rows : Closed S M) {s : Pos}
    (hs : s ∈ S) {w : ℕ} (big : M < w) :
    w ::ₘ s ∈ L ↔ (∀ t, Move s t → w ::ₘ t ∉ L) ∧ (∀ j ∈ s, (w-j) ::ₘ s ∉ L) := by
  obtain ⟨c,rfl⟩ := Quotient.exists_rep s
  have pos (j) (m : j ∈ c) := (rows.bounded _ hs j (mem_coe.mpr m)).1
  have tall (j) (m : j ∈ c) := lt_of_le_of_lt (rows.bounded _ hs j (mem_coe.mpr m)).2 big
  have opts := large_moves w c pos tall (by omega)
  rw [law]
  constructor
  · intro h
    constructor
    · intro t ht
      obtain ⟨q,hq,rfl⟩ := (move_iff c pos t).mp ht
      exact h _ ((opts _).mpr (.inl ⟨q,hq,rfl⟩))
    · intro j m
      exact h _ ((opts _).mpr (.inr ⟨j,mem_coe.mp m,rfl⟩))
  · rintro ⟨g,k⟩ t ht
    rcases (opts t).mp ht with ⟨q,hq,rfl⟩|⟨j,hj,rfl⟩
    · exact g _ ((move_iff c pos ↑q).mpr ⟨q,hq,rfl⟩)
    · exact k j (mem_coe.mpr hj)

/-- Every entry of the next M columns for every core in S. -/
noncomputable def record (L : Set Pos) (S : Finset Pos) (M a : ℕ) :
    Finset (↥S × Fin M) := by
  classical
  exact Finset.univ.filter (fun p => (a+(p.2.val+1)) ::ₘ p.1.val ∈ L)

theorem continuation (law : IsPSet L) (rows : Closed S M)
    (eq : record L S M a = record L S M b)
    (n : ℕ) (pn : 0 < n) (s : Pos) (hs : s ∈ S) :
    (a+n) ::ₘ s ∈ L ↔ (b+n) ::ₘ s ∈ L := by
  induction h : n+s.sum using Nat.strong_induction_on generalizing n s with
  | h k ih =>
    by_cases small : n ≤ M
    · let p : ↥S × Fin M := (⟨s,hs⟩,⟨n-1,by omega⟩)
      have same : p ∈ record L S M a ↔ p ∈ record L S M b := by rw [eq]
      simpa [record,p,show n-1+1=n by omega] using same
    rw [column law rows hs (by omega),column law rows hs (by omega)]
    apply and_congr
    · apply forall_congr'
      intro t
      by_cases hit : Move s t
      · have dec := decreases hit
        exact imp_congr_right fun _ =>
          not_congr (ih (n+t.sum) (by omega) n pn t (rows.internal _ hs _ hit) rfl)
      simp [hit]
    · apply forall_congr'
      intro j
      by_cases m : j ∈ s
      · obtain ⟨pj,lj⟩ := rows.bounded s hs j m
        rw [show a+n-j=a+(n-j) by omega,show b+n-j=b+(n-j) by omega]
        exact imp_congr_right fun _ =>
          not_congr (ih (n-j+s.sum) (by omega) (n-j) (by omega) s hs rfl)
      simp [m]

/-- A common period on the sampled columns. No upper bound on the sample. -/
theorem period (law : IsPSet L) (rows : Closed S M) (pr : 0 < r) :
    ∃ i p : ℕ, i+p ≤ 2^(S.card*M) ∧ 0 < p ∧
      ∀ c, i < c → ∀ s ∈ S, (r*(c+p)) ::ₘ s ∈ L ↔ (r*c) ::ₘ s ∈ L := by
  let B:=2^(S.card*M)
  let state : Fin (B+1) → Finset (↥S × Fin M) := fun i => record L S M (r*i.val)
  have count : Fintype.card (Finset (↥S × Fin M)) < Fintype.card (Fin (B+1)) := by
    rw [Fintype.card_finset,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨u,v,ne,rep⟩ := Fintype.exists_ne_map_eq_of_card_lt state count
  have two : ∃ i j : ℕ, i < j ∧ j ≤ B ∧ record L S M (r*i) = record L S M (r*j) := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact ⟨u.val,v.val,lt,Nat.le_of_lt_succ v.isLt,rep⟩
    exact ⟨v.val,u.val,lt,Nat.le_of_lt_succ u.isLt,rep.symm⟩
  obtain ⟨i,j,lt,le,eq⟩ := two
  refine ⟨i,j-i,by unfold B at le; omega,by omega,?_⟩
  intro c ic s hs
  have pp := Nat.mul_pos pr (show 0 < c-i by omega)
  have ok := continuation law rows eq (r*(c-i)) pp s hs
  rw [← Nat.mul_add,← Nat.mul_add,show i+(c-i)=c by omega,
    show j+(c-i)=c+(j-i) by omega] at ok
  exact ok.symm

#print axioms continuation
#print axioms period
end BCert.CoreBox
