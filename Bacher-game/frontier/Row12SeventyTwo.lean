import Row12First

/- Full list of single additions larger than 72. The recurring classes
   and exact exceptional set are checked against the original game. -/
namespace BCert.Row12
open Multiset
variable {q n M : ℕ}

/-- Six surviving residues, with six extra hits and three omissions. -/
def at72 (n : ℕ) : Bool :=
  decide (n=96 ∨ n=120 ∨ n=176 ∨ n=240 ∨ n=260 ∨ n=264 ∨
    ((n%144=4 ∨ n%144=12 ∨ n%144=16 ∨ n%144=56 ∨ n%144=68 ∨ n%144=100) ∧
      n≠100 ∧ n≠200 ∧ n≠244))

private def check72 (q : ℕ) : Bool :=
  match readAt table [18] (q%36+36), readAt table [72,2,1] (4*q) with
  | some b, some e => (b && e) == at72 (4*q)
  | _,_ => false

set_option maxHeartbeats 0 in
private theorem segment : (List.range' 19 684).all check72 = true := by
  native_decide

private theorem early (lo : 18<q) (hi : q<703) :
    Accept 18 (4*q) ↔ at72 (4*q)=true := by
  obtain ⟨L,law⟩ := exists_game
  have h := List.all_eq_true.mp segment q (memRange lo hi)
  unfold check72 at h
  cases h1 : readAt table [18] (q%36+36) with
  | none => simp [h1] at h
  | some b =>
    cases h2 : readAt table [72,2,1] (4*q) with
    | none => simp [h1,h2] at h
    | some e =>
      simp only [h1,h2,beq_iff_eq] at h
      have p : PairWindow.pair 18 q ∈ L ↔ b=true := by
        rw [PairWindow.swap,PairWindow.pair_same law (by decide : 0<18) (by omega : 0<q)
          (by omega : 0<q%36+36) (by unfold Nat.ModEq;omega)]
        exact sound law table_valid _ _ _ _ rfl h1
      have f : E L (2*18) (2*q) ↔ e=true := by
        unfold E P
        rw [show 2*(2*q)=4*q by omega]
        exact sound law table_valid _ _ _ _ rfl h2
      rw [Accept,joint_iff law (by decide : 0<18) lo,p,f,←h,Bool.and_eq_true]

private theorem allfour (lo : 18<q) : Accept 18 (4*q) ↔ at72 (4*q)=true := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hi : q<703
    · exact early lo hi
    have step := accept_step (by decide : 0<18) (show Start 18 ≤ 4*(q-36) by
      rw [show Start 18 = 2666 by decide]
      omega)
    rw [show 4*(q-36)+8*18=4*q by omega] at step
    rw [step,ih (q-36) (by omega) (by omega)]
    simp only [at72,decide_eq_true_eq]
    omega

/-- All 15 subset tests, for every proposed addition exceeding 72. -/
theorem exact72 (hn : 72<n) :
    Good (members [n,72,2,1]) ↔ at72 n=true := by
  by_cases d : 4 ∣ n
  · obtain ⟨q,rfl⟩ := d
    exact allfour (by omega : 18<q)
  refine iff_of_false (fun g => d ?_) ?_
  · exact Two.obstruction g (by simp [members]) (b:=1) (by simp [members]) (by decide)
      (by simp [members]) (by unfold Two.threshold;omega)
  simp only [at72,decide_eq_true_eq]
  omega

/-- The surviving residues include exactly one pair at distance eight.
    This determines the least period without an aligned success. -/
theorem period72 (M : ℕ) :
    (∃ N, ∀ n≥N, Accept 18 (n+M) ↔ Accept 18 n) ↔ 144 ∣ M := by
  constructor
  · rintro ⟨N,step⟩
    let x := 144*(N+2)+4
    have large : 264 < x := by unfold x;omega
    have hx : N ≤ x := by unfold x;omega
    have a : Accept 18 x := (exact72 (by omega : 72<x)).mpr (by
      simp only [at72,decide_eq_true_eq];unfold x;omega)
    have b : Accept 18 (x+8) := (exact72 (by omega : 72<x+8)).mpr (by
      simp only [at72,decide_eq_true_eq];unfold x;omega)
    have c := (exact72 (by omega : 72<x+M)).mp ((step _ hx).mpr a)
    have d := (exact72 (by omega : 72<x+8+M)).mp ((step (x+8) (by omega)).mpr b)
    simp only [at72,decide_eq_true_eq] at c d
    unfold x at c d
    omega
  rintro ⟨k,rfl⟩
  exact ⟨Start 18,fun _ hn => repeat_add (by decide : 0<18) hn k⟩

theorem eligible72 : Good (members [72,2,1]) := by
  have hit := (exact72 (by decide : 72<96)).mpr (by decide)
  exact fun L law U ne sub => hit L law U ne
    (fun _ h => List.mem_cons.mpr (.inr (sub h)))

/-- No larger multiple of 72 works. This does not forbid the other residues. -/
theorem no_multiple72 (hn : 72<n) (div : 72 ∣ n) : ¬Good (members [n,72,2,1]) := by
  rw [exact72 hn]
  simp only [at72,decide_eq_true_eq]
  omega

/-- The least third heap whose good triple with 1,2 admits no further
    multiple of that third heap. -/
theorem minimal72 :
    IsLeast {a : ℕ | 2<a ∧ Good (members [a,2,1]) ∧
      ∀ n>a, a ∣ n → ¬Good (members [n,a,2,1])} 72 := by
  refine ⟨⟨by decide,eligible72,fun _ hn div => no_multiple72 hn div⟩,?_⟩
  rintro a ⟨ha,ok,block⟩
  by_contra! lt
  exact block (2*a*1) (by omega) ⟨2,by omega⟩
    (all_smaller ha lt ok (by decide : 0<1))

#print axioms exact72
#print axioms period72
#print axioms minimal72
end BCert.Row12
