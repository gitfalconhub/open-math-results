import RiseGreedy
namespace BCert.Stitch
open Window Window.Runs RiseTransfer Classical
noncomputable section

/- On each edge either direction may be permitted. At a single-sign
   edge both greedy walks end on the same side. With both signs they
   toggle. With neither sign they do nothing. -/
def active (up down : Word) (j : Nat) := bit (up j ∨ down j)

def missed (up down : Word) (j : Nat) :=
  bit ((up j ∨ down j) ∧ (walk up down False j ↔ walk up down True j) ∧
    (walk up down False j ↔ walk up down False (j+1)))

theorem together (up down : Word) (j : Nat) :
    (walk up down False j ↔ walk up down True j) ↔
      ∃ s, s<j ∧ ¬(up s ↔ down s) := by
  induction j with
  | zero => simp [walk]
  | succ j ih =>
    rw [walk.eq_2 up down False j,walk.eq_2 up down True j]
    have r : (∃ s, s<j+1 ∧ ¬(up s ↔ down s)) ↔
        (∃ s, s<j ∧ ¬(up s ↔ down s)) ∨ ¬(up j ↔ down j) := by
      constructor
      · rintro ⟨s,lt,p⟩
        by_cases a : s=j
        · right; exact a ▸ p
        · exact Or.inl ⟨s,by omega,p⟩
      · rintro (⟨s,lt,p⟩|p)
        · exact ⟨s,by omega,p⟩
        · exact ⟨j,by omega,p⟩
    rw [r,←ih]
    grind only

theorem equalBefore (up down : Word) (j : Nat)
    (h : ¬(walk up down False j ↔ walk up down True j)) :
    changes (walk up down False) 0 j = changes (walk up down True) 0 j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have b : ¬(walk up down False j ↔ walk up down True j) := by
      intro e
      obtain ⟨s,lt,z⟩ := (together up down j).mp e
      exact h ((together up down _).mpr ⟨s,by omega,z⟩)
    have a : delta (walk up down False) j = delta (walk up down True) j := by
      unfold delta
      grind only
    unfold changes at *
    rw [total,total,Nat.zero_add,ih b,a]

theorem addSign (up down : Word) (j : Nat) :
    cap up down (j+1) + missed up down j = cap up down j + active up down j := by
  let f := walk up down False
  let g := walk up down True
  have e : ¬(f j ↔ g j) → changes f 0 j = changes g 0 j := equalBefore up down j
  have w : f (j+1) ↔ if f j then ¬down j else up j := by rw [show f=walk up down False by rfl,walk.eq_2]
  have z : g (j+1) ↔ if g j then ¬down j else up j := by rw [show g=walk up down True by rfl,walk.eq_2]
  change max (changes f 0 (j+1)) (changes g 0 (j+1)) +
    bit ((up j ∨ down j) ∧ (f j ↔ g j) ∧ (f j ↔ f (j+1))) =
    max (changes f 0 j) (changes g 0 j) + bit (up j ∨ down j)
  have add (u : Word) : changes u 0 (j+1) = changes u 0 j + delta u j := by
    simp [changes,total]
  rw [add,add]
  unfold bit delta
  by_cases a : f j <;> by_cases b : g j <;> by_cases u : up j <;> by_cases d : down j <;>
    simp [a,b,u,d] at e w z <;> simp [a,b,u,d,w,z] <;> omega

theorem signFormula (up down : Word) (n : Nat) :
    cap up down n + total (missed up down) 0 n = total (active up down) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total,total,Nat.zero_add]
    have h := addSign up down n
    omega

#print axioms together
#print axioms equalBefore
#print axioms addSign
#print axioms signFormula
end
end BCert.Stitch
