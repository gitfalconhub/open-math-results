import PartnerVariation

/-!
Each discrepancy at a marked site produces a different successful
residue. Since editing one bit affects at most two edges, the excess
of the required variation gives a quantitative lower bound.
-/
namespace BCert.Row12.UnitRows.Variation
open Progression
open PairWindow (pair)
variable {L : Set Pos} {k r : ℕ}

private theorem edge (a b c d : Bool) :
    cost a c + cost c d ≤ cost b d + cost a b + 2 * (if c=d then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem edits (f g : ℕ → Bool) (xs : List ℕ) :
    ∀ a b, walk a (xs.map f) ≤ walk b (xs.map g) + cost a b +
      2*(xs.filter fun i => f i != g i).length := by
  induction xs with
  | nil => simp [walk]
  | cons i xs ih =>
    intro a b
    have h := ih (f i) (g i)
    have e := edge a b (f i) (g i)
    by_cases eq : f i = g i
    · simp only [if_pos eq] at e
      simp only [List.map_cons,walk,List.filter_cons,bne_iff_ne,ne_eq,eq,not_true_eq_false,
        if_false]
      rw [eq] at h e
      omega
    · simp only [if_neg eq] at e
      simp only [List.map_cons,walk,List.filter_cons,bne_iff_ne,if_pos eq,List.length_cons]
      omega

theorem edit_bound (f g : ℕ → Bool) (xs : List ℕ) :
    changes (xs.map f) ≤ changes (xs.map g) + 2*(xs.filter fun i => f i != g i).length := by
  have x := edits f g xs false false
  have y := edits f g xs true true
  simp only [cost,ite_true] at x y
  unfold changes
  omega

def liftSite (k r : ℕ) : ℕ := if r%2=1 then r else r+k

private theorem atSite (law : IsPSet L) (odd : k%2=1) (m : Marked L k r)
    (diff : bit (r%2=0) ≠ bit (Probe L 1 k r)) :
    let i := liftSite k r
    0 < i ∧ i < 2*k ∧ i%2=1 ∧ i.Coprime k ∧ Good (members [4*spot 1 k i,4*k,2,1]) := by
  obtain ⟨pr,rk,u,pm⟩ := m
  have pk : 0<k := by omega
  have ne : ¬(r%2=0 ↔ Probe L 1 k r) := fun x => diff (congrArg bit (propext x))
  have ok (i : ℕ) (pi : 0 < i) (p : pair k i ∈ L) (b : Probe L 1 k i) :
      Good (members [4*spot 1 k i,4*k,2,1]) := by
    have z := (test law (by decide : 0<1) pk pi).mpr ⟨p,b⟩
    simpa only [Nat.one_mul,Accept] using z
  dsimp only [liftSite]
  split
  next ro =>
    refine ⟨pr,by omega,ro,u,ok r pr (pm.mpr ro) ?_⟩
    by_contra bad
    exact ne ⟨fun _ => by omega,fun h => (bad h).elim⟩
  next re =>
    have eq : r+k ≡ r [MOD k] := by
      change (r+k)%k=r%k
      rw [Nat.add_mod_right]
    obtain ⟨p,b⟩ := toggle law pk pr
    refine ⟨by omega,by omega,by omega,eq.gcd_eq.trans u,
      ok (r+k) (by omega) (p.mpr (mt pm.mp re)) (b.mpr ?_)⟩
    exact fun x => ne ⟨fun _ => x,fun _ => by omega⟩

/-- Distinct successful residues in the original short window. -/
theorem many (law : IsPSet L) (odd : k%2=1) :
    ∃ R : List ℕ, R.Nodup ∧ required L k ≤ actual L k + 2*R.length ∧
      ∀ i ∈ R, 0 < i ∧ i < 2*k ∧ i%2=1 ∧ i.Coprime k ∧
        Good (members [4*spot 1 k i,4*k,2,1]) := by
  let f := fun r : ℕ => bit (r%2=0)
  let g := fun r : ℕ => bit (Probe L 1 k r)
  let bad := (chosen L k).filter fun i => f i != g i
  have sub : (chosen L k).Sublist (sites k) := List.filter_sublist
  have nd : bad.Nodup := by
    have ns : (sites k).Nodup := List.nodup_range' 1
    exact (ns.sublist sub).sublist List.filter_sublist
  have marked (r : ℕ) (hr : r ∈ bad) : Marked L k r := by
    have x : r ∈ chosen L k := (List.mem_filter.mp hr).1
    have z : bit (Marked L k r)=true := (List.mem_filter.mp x).2
    classical
    simpa [bit] using z
  refine ⟨bad.map (liftSite k),nd.map_on ?_,?_,?_⟩
  · intro i hi j hj e
    have lt := (marked i hi).2.1
    have gt := (marked j hj).2.1
    unfold liftSite at e
    split_ifs at e <;> omega
  · rw [List.length_map]
    exact (edit_bound f g (chosen L k)).trans
      (Nat.add_le_add_right (erase_le (sub.map g)) _)
  intro i hi
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hi
  exact atSite law odd (marked r hr) (bne_iff_ne.mp (List.mem_filter.mp hr).2)

#print axioms edit_bound
#print axioms many
end BCert.Row12.UnitRows.Variation
