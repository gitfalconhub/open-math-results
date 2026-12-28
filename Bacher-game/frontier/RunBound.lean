import Windows

namespace BCert.Window
variable {a n w : Nat} {v : Word}

/-- Every block of w consecutive sites in [a,a+n] contains
    both outcomes. -/
def Mixed (v : Word) (a n w : Nat) :=
  ∀ b, a ≤ b → b+w ≤ a+n+1 →
    (∃ r, b≤r ∧ r<b+w ∧ v r) ∧ (∃ r, b≤r ∧ r<b+w ∧ ¬v r)

theorem both_change (hp : 0<w) (h : Mixed v a n w) (hw : w≤n+1) :
    0 < changes v a (w-1) := by
  apply Nat.pos_of_ne_zero
  intro eq
  obtain ⟨⟨r,lr,hr,u⟩,⟨s,ls,hs,t⟩⟩ := h a (by omega) (by omega)
  have all (j : Nat) (l : a≤j) (r : j<a+w) : v j ↔ v a := by
    have le : j-a ≤ w-1 := by omega
    have q : changes v a (j-a) ≤ changes v a (w-1) := mono le
    have z := constant (v:=v) (a:=a) (Nat.zero_le (j-a))
      (show changes v a (j-a) = changes v a 0 by rw [show changes v a 0=0 from rfl];omega)
    rw [show a+(j-a)=j by omega] at z
    exact z.symm
  exact t ((all s ls hs).mpr ((all r lr hr).mp u))

/-- Disjoint edge intervals. No wrap from the last site to the first. -/
theorem many (hp : 1<w) (h : Mixed v a n w) :
    n+1 ≤ (changes v a n+1)*(w-1) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases small : n+1<w
    · rw [Nat.succ_mul]
      omega
    have pos := both_change (by omega) h (by omega)
    have sub : Mixed v (a+(w-1)) (n-(w-1)) w := by
      intro b l u
      exact h b (by omega) (by omega)
    have next := ih _ (by omega : n-(w-1)<n) sub
    have add : changes v a n = changes v a (w-1) +
        changes v (a+(w-1)) (n-(w-1)) := splitCost (by omega)
    have grow := Nat.mul_le_mul_right (w-1)
      (show (changes v (a+(w-1)) (n-(w-1))+1)+1 ≤ changes v a n + 1 by omega)
    rw [Nat.succ_mul] at grow
    omega

#print axioms both_change
#print axioms many
end BCert.Window
