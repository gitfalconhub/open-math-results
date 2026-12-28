import BandSignals

namespace BCert.Second

/-- An odd mixed pulse and a preceding-row E witness at every later even sample. -/
def LastOdd (p : Field) (i T r : Nat) : Prop :=
  ∃ t, 2 ≤ t ∧ t < T ∧ t%2 = 1 ∧
    ¬Z p (i-1) (atX i t r - 1) ∧ Z p (i-1) (atX i t r - 2) ∧
    ∀ s, t < s → s ≤ T → s%2 = 0 → p.E (i-1) (atX i s r - 1)

/-- After the odd pulse, only the even samples need free steps.
The intervening odd zeros follow from exclusion at distance i. -/
theorem lastOdd_yes {p : Field} {i r T : Nat} (l : Laws p) (hi : 6 ≤ i)
    (hr : 1 ≤ r) (fit : 2*r < i) (ev : T%2 = 0) (u : LastOdd p i T r) :
    band p i T r := by
  obtain ⟨t, ht, lt, odd, absent, prev, guards⟩ := u
  have start : ¬band p i t r := pulseOff l hi hr fit ht (.inr ⟨odd, absent, prev⟩)
  have track : ∀ s, t ≤ s → s ≤ T →
      (s%2 = 0 → band p i s r) ∧ (s%2 = 1 → ¬band p i s r) := by
    intro s
    induction s with
    | zero => intro h; omega
    | succ s ih =>
      intro lo up
      by_cases same : s+1 = t
      · rw [same]
        exact ⟨fun h => by omega, fun _ => start⟩
      obtain ⟨yes, no⟩ := ih (by omega) (by omega)
      constructor
      · intro even
        have safe : Shield p i (s+1) r :=
          ⟨guards (s+1) (by omega) up even, fun h => by omega⟩
        exact freeStep l hi hr fit (by omega) safe (no (by omega))
      · intro _
        exact apart l hi hr (by omega) (yes (by omega))
  exact (track T (Nat.le_of_lt lt) (Nat.le_refl _)).1 ev

#print axioms lastOdd_yes

end BCert.Second

