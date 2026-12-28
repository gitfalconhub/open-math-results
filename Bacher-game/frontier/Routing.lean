import Windows

/-!
Finite sums on a sequence of time intervals with a common upper bound.
The lower cuts may exceed the upper bound. Such intervals are empty.
-/

namespace BCert.Window

theorem total_pt {f g : Nat → Nat} {a n : Nat}
    (h : ∀ i, a ≤ i → i < a+n → f i ≤ g i) :
    total f a n ≤ total g a n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [total, total]
    exact Nat.add_le_add (ih (fun i ai hi => h i ai (by omega)))
      (h (a+n) (by omega) (by omega))

theorem total_sum {f g : Nat → Nat} {a n : Nat} :
    total (fun i => f i + g i) a n = total f a n + total g a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, total, ih]
    omega

/-- Sum at edge r over times strictly after its cut and at most T. -/
def sky (u : Nat → Nat) (T : Nat) (f : Nat → Nat → Nat) (r : Nat) :=
  total (fun s => f (s+1) r) (u r) (T-u r)

private theorem tail_le {f : Nat → Nat} {p q T : Nat} (hpq : p ≤ q) :
    total f q (T-q) ≤ total f p (T-p) := by
  by_cases hq : q ≤ T
  · have h := splitCost (c := f) (a := p) (l := q-p) (h := T-p) (by omega)
    rw [show p+(q-p) = q by omega, show T-p-(q-p) = T-q by omega] at h
    omega
  rw [show T-q = 0 by omega, total]
  exact Nat.zero_le _

private theorem total_head {f : Nat → Nat} {a n : Nat} :
    total f a (n+1) = f a + total f (a+1) n := by
  have h := splitCost (c := f) (a := a) (l := 1) (h := n+1) (by omega)
  simpa only [show n+1-1 = n by omega, show total f a 1 = f a by simp [total]] using h

/-- The outgoing sum at each edge covers the incoming sum at the next edge.
Only the initial incoming sum remains on the right. -/
theorem route {u : Nat → Nat} {a n T : Nat} {b c carry : Nat → Nat → Nat}
    (inc : ∀ r, a ≤ r → r+1 < a+n → u r ≤ u (r+1))
    (localBound : ∀ r, a ≤ r → r < a+n → ∀ t, u r < t → t ≤ T →
      b t r + carry t (r+1) ≤ c t r + carry t r) :
    total (sky u T b) a n ≤ total (sky u T c) a n + sky u T carry a := by
  induction n generalizing a with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have first : sky u T b a + total (fun s => carry (s+1) (a+1)) (u a) (T-u a)
        ≤ sky u T c a + sky u T carry a := by
      unfold sky
      rw [← total_sum, ← total_sum]
      apply total_pt
      intro s hs ht
      exact localBound a (Nat.le_refl a) (by omega) (s+1) (by omega) (by omega)
    rw [total_head, total_head]
    by_cases hn : n = 0
    · rw [hn, total, total]
      omega
    have next : sky u T carry (a+1) ≤ total (fun s => carry (s+1) (a+1)) (u a) (T-u a) :=
      tail_le (inc a (Nat.le_refl a) (by omega))
    have rest := ih (a := a+1)
      (fun r hr hu => inc r (by omega) (by omega))
      (fun r hr hu => localBound r (by omega) (by omega))
    omega

#print axioms total_pt
#print axioms total_sum
#print axioms route

end BCert.Window
