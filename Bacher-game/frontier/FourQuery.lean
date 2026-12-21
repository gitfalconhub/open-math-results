import FourCheck
import AllSeeds

/- The obstruction at 2 cannot be extended to a uniform claim for triples
   rooted at 4. This proves individual extensions only. -/
namespace BCert.Four
open Multiset

private theorem cut : cutoff = 12273 := rfl

private theorem advance {c : List ℕ} {w x : ℕ}
    (h : ready book cutoff w (c,0) = true) (hx : cutoff ≤ x) :
    readAt book c (x+w) = readAt book c x := by
  simpa only [sample,Nat.sub_zero] using shiftSample (e:=(c,0)) h hx

theorem ban {b x : ℕ} (hb : b < 273) (ob : b%2=1) (hx : 12273 ≤ x) (ox : x%2=1) :
    exclude b x = true := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases lt : x < 12273+8
    · have h := List.all_eq_true.mp exclusions b (List.mem_range.mpr hb)
      rw [if_pos ob] at h
      have q := List.all_eq_true.mp h x (memRange (by rw [cut];omega) (by rw [cut];omega))
      simpa [ox] using q
    let y := x-8
    have hy : 12273 ≤ y := by unfold y; omega
    have E : y+8=x := by unfold y;omega
    have H := ih y (by omega) hy (by omega)
    rw [←E]
    simp only [exclude,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq] at H ⊢
    rcases H with ⟨c,hc,⟨ne,r⟩,z⟩|q
    · exact Or.inl ⟨c,hc,⟨ne,r⟩,(advance r (by rw [cut];omega)).trans z⟩
    · exact Or.inr q

/-- No odd partner below 273 works with 4 and arbitrarily large odd additions. -/
theorem small {b x : ℕ} (hb : b<273) (ob : b%2=1) (hx : 12273≤x) (ox : x%2=1) :
    ¬Good (members [x,4,b]) := by
  intro g
  obtain ⟨L,law⟩ := exists_game
  have nd : [x,4,b].Nodup := by simp;omega
  have H := ban hb ob hx ox
  simp only [exclude,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at H
  rcases H with ⟨c,hc,_,z⟩|q
  · have m : (norm [4,b]).Perm [4,b] := List.mergeSort_perm _ _
    have p : [x,4,b].Perm (x::norm [4,b]) := m.symm.cons x
    have gg : Good (members (x::norm [4,b])) := by
      have E : members (x::norm [4,b])=members [x,4,b] := by
        ext v
        exact p.mem_iff.symm
      rwa [E]
    have h := needed gg (p.nodup_iff.mp nd) ((List.mem_sublists.mp hc).cons_cons x)
      (by simp) L law
    exact Bool.false_ne_true ((sound law verified _ x c false rfl z).mp h)
  · have h := needed (t:=[4,b]) g nd (List.sublist_cons_of_sublist x (List.Sublist.refl _))
      (by simp) L law
    exact Bool.false_ne_true ((peek_sound law verified q).mp h)

private theorem core_good : Good (members [273,4]) := by
  intro L law U ne sub
  let t := [273,4].filter fun x => decide (x ∈ U)
  have h : t.Sublist [273,4] := List.filter_sublist
  have eq : (↑t : Pos) = U.val := by
    apply le_antisymm
    · rw [le_iff_subset (coe_nodup.mpr ((by decide : [273,4].Nodup).sublist h))]
      intro x hx
      exact of_decide_eq_true (List.mem_filter.mp (mem_coe.mp hx)).2
    · rw [le_iff_subset U.nodup]
      intro x hx
      exact mem_coe.mpr (List.mem_filter.mpr ⟨sub hx,decide_eq_true hx⟩)
  have nz : t≠[] := by
    intro E
    obtain ⟨x,hx⟩ := ne
    change x ∈ U.val at hx
    rw [←eq,E] at hx
    simp at hx
  have check := List.all_eq_true.mp first t (List.mem_sublists.mpr h)
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at check
  rw [←eq]
  exact (peek_sound law verified (check.2.resolve_left nz)).mpr rfl

/-- Every term in this progression works separately with 4 and 273. -/
theorem progression (k : ℕ) : Good (members [13649+2184*k,273,4]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [extension_tests law [273,4] (by decide) (by simp;omega)]
  refine ⟨core_good,?_⟩
  intro c hc
  have check := List.all_eq_true.mp first c hc
  simp only [Bool.and_eq_true,beq_iff_eq] at check
  have H : readAt book c (13649+2184*k)=some true := by
    induction k with
    | zero => exact check.1.2
    | succ j ih =>
      rw [Nat.mul_succ, ←Nat.add_assoc,advance check.1.1 (by rw [cut];omega)]
      exact ih
  exact (sound law verified _ _ c true rfl H).mpr rfl

#print axioms small
#print axioms progression
end BCert.Four
