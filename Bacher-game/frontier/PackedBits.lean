import VerifyBook

/- Use a single natural number as a row of answers, indexed by the
   large heap. Check all strictly upper-triangular entries at once. -/
namespace BCert.Packed

abbrev Read := List ℕ → Option ℕ

def sample (f : Read) (y : ℕ) (e : Edge) : Option Bool :=
  (f e.1).map fun z => z.testBit (y-e.2)

def optionBits (f : Read) : List Edge → Option ℕ
  | [] => some 0
  | e :: es => do
    let z ← f e.1
    let r ← optionBits f es
    return (z <<< e.2) ||| r

def high (f : Read) (c : List ℕ) (x n r : ℕ) : Bool :=
  match optionBits f (edges c) with
  | none => false
  | some z =>
    let m := (2^(n+1)-1) ^^^ (2^(x+1)-1)
    ((z ^^^ r) &&& m) == m

private theorem bit_iff (f : Read) (es : List Edge) (y : ℕ) {z : ℕ}
    (lim : ∀ e ∈ es, e.2 ≤ y) (ok : optionBits f es = some z) :
    (z.testBit y = false ↔ ∀ e ∈ es, sample f y e = some false) ∧
    (z.testBit y = true ↔ ∃ e ∈ es, sample f y e = some true) := by
  induction es generalizing z with
  | nil =>
    simp [optionBits] at ok
    simp [←ok]
  | cons e es ih =>
    cases h : f e.1 with
    | none => simp [optionBits,h] at ok
    | some a =>
      cases q : optionBits f es with
      | none => simp [optionBits,h,q] at ok
      | some b =>
        simp [optionBits,h,q] at ok
        have h1 : sample f y e = some (a.testBit (y-e.2)) := by simp [sample,h]
        have it := ih (fun d hd => lim d (List.mem_cons_of_mem _ hd)) q
        rw [←ok,Nat.testBit_or,Nat.testBit_shiftLeft,decide_eq_true (show y ≥ e.2 from lim e (by simp))]
        simp only [Bool.true_and,Bool.or_eq_false_iff,Bool.or_eq_true,it.1,it.2,
          List.forall_mem_cons,h1,Option.some.injEq,true_and]
        simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,h1,Option.some.injEq]

theorem high_ok {f : Read} {c : List ℕ} {x n r y : ℕ}
    (ok : high f c x n r = true) (big : ∀ a ∈ c, a ≤ x) (lo : x < y) (hi : y ≤ n) :
    verifies (r.testBit y) (edges c) (sample f y) = true := by
  have lim : ∀ e ∈ edges c, e.2 ≤ y := by
    intro e he
    simp only [edges,List.mem_append,List.mem_map] at he
    rcases he with ⟨_,_,rfl⟩|⟨a,ha,rfl⟩
    · exact Nat.zero_le _
    exact (big a ha).trans lo.le
  unfold high at ok
  cases q : optionBits f (edges c) with
  | none => simp [q] at ok
  | some z =>
    rw [q] at ok
    have eq := congrArg (fun a : ℕ => a.testBit y) (eq_of_beq ok)
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show y < n+1 by omega),decide_eq_false (show ¬ y < x+1 by omega)] at eq
    have it := bit_iff f (edges c) y lim q
    cases hr : r.testBit y with
    | true =>
      have zero : z.testBit y = false := by cases h : z.testBit y <;> simp_all
      simpa [verifies] using it.1.mp zero
    | false =>
      have one : z.testBit y = true := by cases h : z.testBit y <;> simp_all
      simpa [verifies] using it.2.mp one

#print axioms high_ok
end BCert.Packed
