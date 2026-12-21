import FourQuery
import Reflect

namespace BCert.Four

def passes (x : ℕ) : Bool :=
  ([273,4] : List ℕ).sublists.all fun c => readAt book c x == some true

def choices : List ℕ := (List.range 2184).filter fun i => passes (12273+i)

/-- Count the successful offsets and compare the test to a single pair
    condition in one common period. -/
theorem column : choices.length = 136 ∧
    ∀ i ∈ List.range 2184, passes (12273+i) =
       (decide ((12273+i)%8=1) && (readAt book [273] (12273+i) == some true)) := by
  have h : (decide (choices.length = 136) && (List.range 2184).all fun i =>
    passes (12273+i) == (decide ((12273+i)%8=1) && (readAt book [273] (12273+i) == some true))) = true :=
    by native_decide
  simpa only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] using h

private theorem filled {c : List ℕ} (hc : c ∈ ([273,4] : List ℕ).sublists)
    {x : ℕ} (hx : 12273 ≤ x) : ∃ v, readAt book c x = some v := by
  have R := List.all_eq_true.mp first c hc
  simp only [Bool.and_eq_true] at R
  have u := R.1.1
  unfold ready at u
  unfold readAt
  cases h : book[c]? with
  | none => simp [h] at u
  | some r =>
    simp [h] at u
    have b : cutoff = 12273 := rfl
    simp [show r.lo ≤ x by omega, u.2.2.1]

private theorem lift {c : List ℕ} (hc : c ∈ ([273,4] : List ℕ).sublists)
    {x : ℕ} (hx : 12273 ≤ x) (k : ℕ) :
    readAt book c (x+2184*k) = readAt book c x := by
  have R := List.all_eq_true.mp first c hc
  simp only [Bool.and_eq_true] at R
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    have b : cutoff = 12273 := rfl
    have h := shiftSample (e:=(c,0)) R.1.1 (show cutoff ≤ x+2184*k by omega)
    simp only [sample,Nat.sub_zero] at h
    exact h.trans ih

private theorem test {x : ℕ} (hx : 12273≤x) :
    Good (members [x,273,4]) ↔ passes x = true := by
  obtain ⟨L,law⟩ := exists_game
  have G : Good (members [273,4]) :=
    ((extension_tests law [273,4] (by decide) (x:=13649+2184*0) (by decide)).mp
      (progression 0)).1
  rw [extension_tests law [273,4] (by decide) (by simp;omega), and_iff_right G,
    passes,List.all_eq_true]
  refine forall_congr' fun c => forall_congr' fun hc => ?_
  obtain ⟨v,h⟩ := filled hc hx
  rw [sound law verified _ x c v rfl h,h]
  simp

/-- The exact repeating set of offsets, with cardinality in column. -/
theorem blocks {i : ℕ} (hi : i<2184) (k : ℕ) :
    Good (members [12273+i+2184*k,273,4]) ↔ i ∈ choices := by
  rw [test (by omega),choices,List.mem_filter,and_iff_right (List.mem_range.mpr hi)]
  simp only [passes,List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun hc => by rw [lift hc (by omega)]

/-- No even candidate survives. For the remaining class the two-pile test
    against 273 is both necessary and sufficient. -/
theorem exact_tail {L : Set Pos} (law : IsPSet L) {x : ℕ} (hx : 12273 ≤ x) :
    Good (members [x,273,4]) ↔ x%8=1 ∧ PairWindow.pair x 273 ∈ L := by
  let i := (x-12273)%2184
  let k := (x-12273)/2184
  have hi : i<2184 := Nat.mod_lt _ (by decide)
  have E : x=12273+i+2184*k := by unfold i k;omega
  have hc : [273] ∈ ([273,4] : List ℕ).sublists := by decide
  obtain ⟨v,h⟩ := filled hc (show 12273 ≤ 12273+i by omega)
  rw [E,blocks hi,choices,List.mem_filter,and_iff_right (List.mem_range.mpr hi),column.2 i
    (List.mem_range.mpr hi)]
  have F := (lift hc (show 12273 ≤ 12273+i by omega) k).trans h
  rw [sound law verified (PairWindow.pair _ _) _ [273] v rfl F,h]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Option.some.injEq]
  exact and_congr_left' (by omega)

#print axioms column
#print axioms blocks
#print axioms exact_tail
end BCert.Four
