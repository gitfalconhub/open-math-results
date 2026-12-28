import ThirdSet

/- The short forced-move evaluator follows ThirdCore's private value
   and value_ok. Reducing the second pile first makes the number of
   forced subtractions independent of the size of an extension witness. -/
namespace PairWindow
variable {L : Set Pos} {a b n : ℕ}

private def subtractValue : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | i+1,x,y =>
    if x=y then false else if x<y then !(subtractValue i x (y-x))
    else !(subtractValue i (x-y) y)

private theorem subtractValue_ok (law : IsPSet L) (pa : 0 < a) (pb : 0 < b)
    (enough : a+b ≤ n) : pair a b ∈ L ↔ subtractValue n a b = true := by
  induction n generalizing a b with
  | zero => omega
  | succ n ih =>
    rw [subtractValue]
    split
    · subst b
      exact iff_of_false (diag law _ pa) (by decide)
    split
    · have e := subtract law (b-a) a (by omega) pa
      rw [Nat.sub_add_cancel (by omega),swap b a,swap (b-a) a,
        ih (b:=b-a) pa (by omega) (by omega)] at e
      simp [e]
    have e := subtract law (a-b) b (by omega) pb
    rw [Nat.sub_add_cancel (by omega),ih (a:=a-b) (by omega) pb (by omega)] at e
    simp [e]

def shortValue (a b : ℕ) : Bool :=
  let r := (b-1)%(2*a)+1
  subtractValue (a+r) a r

theorem shortValue_ok (law : IsPSet L) (pa : 0 < a) (pb : 0 < b) :
    pair a b ∈ L ↔ shortValue a b = true := by
  let r := (b-1)%(2*a)+1
  have same : b ≡ r [MOD 2*a] := by
    have base : b-1 ≡ (b-1)%(2*a) [MOD 2*a] := by simp [Nat.ModEq]
    simpa [r,Nat.sub_add_cancel pb] using base.add_right 1
  rw [swap,pair_same law pa pb (by unfold r;omega) same,swap]
  exact subtractValue_ok law pa (by unfold r;omega) le_rfl

#print axioms shortValue_ok
end PairWindow
