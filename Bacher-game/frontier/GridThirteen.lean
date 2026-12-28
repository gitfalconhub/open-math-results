import ChainLong

/-!
At scale 13 the short directions for rows five and six can be checked
by the kernel directly. Three columns in row five take a different reply.
-/
namespace BCert.Chain

private def tryAt (C : ℕ) : ℕ → ℕ → ℕ
  | 0, q => q
  | fuel+1, q => if C/q%2=0 then q else tryAt C fuel (q+1)

private def smallQ (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if j=0 then 1 else tryAt ((d+(j+1))*13-1) 11 (smallQ d j+13)

private def works (d k : ℕ) : Bool :=
  (List.range' 2 (k-1)).all fun j =>
    let b := smallQ d
    decide ((j-1)*13 < b j ∧ b j < j*13 ∧ ((d+j)*13-1)/b j%2=0 ∧
      (j < k → b j+13 ≤ b (j+1)))

private theorem small_sound {d k : ℕ} (ok : works d k = true) : Fitted 13 k d := by
  simp only [works,List.all_eq_true,decide_eq_true_eq] at ok
  have idx (j : ℕ) (lo : 2≤j) (hi : j≤k) : j ∈ List.range' 2 (k-1) :=
    List.mem_range'.mpr ⟨j-2,by omega,by omega⟩
  refine ⟨smallQ d,?_,?_⟩
  · intro j lo hi
    obtain ⟨l,r,ev,_⟩ := ok j (idx j lo hi)
    exact ⟨l,r,ev⟩
  · intro j lo hi
    exact (ok j (idx j lo hi.le)).2.2.2 hi

private def needed5 (d : ℕ) : Prop :=
  6≤d ∧ d%2=0 ∧ d≠8 ∧ d≠10 ∧ d≠20

private def needed6 (d : ℕ) : Prop := 6≤d ∧ (d+6)%12=0

private instance (d : ℕ) : Decidable (needed5 d) := by unfold needed5; infer_instance
private instance (d : ℕ) : Decidable (needed6 d) := by unfold needed6; infer_instance

set_option maxHeartbeats 5000000 in
private theorem grid :
    ((List.range 252).all fun d =>
      (if needed5 d then works d 5 else true) &&
      (if needed6 d then works d 6 else true)) = true := by
  decide +kernel

theorem shortFiveSix {d k : ℕ} (short : d < 252)
    (kind : (k=5 ∧ 6≤d ∧ d%2=0 ∧ d≠8 ∧ d≠10 ∧ d≠20) ∨
      (k=6 ∧ 6≤d ∧ (d+6)%12=0)) : Fitted 13 k d := by
  have row := List.all_eq_true.mp grid d (List.mem_range.mpr short)
  simp only [Bool.and_eq_true] at row
  apply small_sound
  rcases kind with ⟨rfl,h⟩|⟨rfl,h⟩
  · simpa only [if_pos (show needed5 d from h)] using row.1
  · simpa only [if_pos (show needed6 d from h)] using row.2

#print axioms shortFiveSix
end BCert.Chain
