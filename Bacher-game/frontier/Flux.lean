import Windows

/-!
Variation of a sequence of binary words with no consecutive ones in time.
An edge is indexed by its left endpoint. Each edge may start at its own
time, even when the resulting sequence of cuts is not monotone.
-/
namespace BCert.Window.Flux
open Classical
noncomputable section

def misses (w : Nat → Word) (t r : Nat) : Nat :=
  if ¬w (t-1) r ∧ ¬w t r then 1 else 0

def births (w : Nat → Word) (t r : Nat) : Nat :=
  if w t r ∧ ¬w (t-1) (r+1) ∧ ¬w t (r+1) then 1 else 0

def losses (w : Nat → Word) (t r : Nat) : Nat :=
  if ¬w (t-1) r ∧ ¬w t r ∧ w (t-1) (r+1) then 1 else 0

/-- Count events at times strictly after the cut, up to and including T. -/
def after (f : Nat → Nat → Nat) (T c r : Nat) : Nat :=
  total (fun s => f (s+1) r) c (T-c)

variable {w : Nat → Word} {u : Nat → Nat} {a n t r c T : Nat}

/-- Every site belongs to one of three classes, according to which of the
two successive times has a one, or whether both have zero. -/
theorem step (left : w t r → ¬w (t+1) r)
    (right : w t (r+1) → ¬w (t+1) (r+1)) :
    delta (w (t+1)) r + 2 * losses w (t+1) r + misses w (t+1) (r+1) =
    delta (w t) r + 2 * births w (t+1) r + misses w (t+1) r := by
  by_cases x : w t r <;> by_cases y : w (t+1) r <;>
    by_cases z : w t (r+1) <;> by_cases v : w (t+1) (r+1) <;>
    simp_all [births, losses, misses, delta]

/-- Accumulate the balance on one edge over an arbitrary time interval. -/
theorem edgeBalance (le : c ≤ T)
    (sep : ∀ t, c ≤ t → t < T →
      (w t r → ¬w (t+1) r) ∧ (w t (r+1) → ¬w (t+1) (r+1))) :
    delta (w T) r + 2 * after (losses w) T c r + after (misses w) T c (r+1) =
    delta (w c) r + 2 * after (births w) T c r + after (misses w) T c r := by
  induction le with
  | refl => simp [after, total]
  | @step i hi ih =>
    have ci : c ≤ i := hi
    have prev := ih (fun t lo lt => sep t lo (by omega))
    have h := sep i hi (by omega)
    have next := step h.1 h.2
    simp only [after, Nat.succ_sub ci, total, Nat.add_sub_of_le ci] at prev ⊢
    rw [Nat.succ_eq_add_one i]
    omega

/-- At site r the preceding edge uses the cut at r-1. At the left
endpoint use the first edge's cut, also for an empty interval. -/
def incoming (w : Nat → Word) (u : Nat → Nat) (T a r : Nat) : Nat :=
  after (misses w) T (u (max a (r-1))) r

def refund (w : Nat → Word) (u : Nat → Nat) (T a r : Nat) : Nat :=
  incoming w u T a r - after (misses w) T (u r) r

def charge (w : Nat → Word) (u : Nat → Nat) (T a r : Nat) : Nat :=
  after (misses w) T (u r) r - incoming w u T a r

/-- Exact balance, with all losses and boundary terms retained. The two
subtractions at each internal site record the positive and negative parts
of the same difference. No order condition on cuts is needed. -/
theorem balance
    (sep : ∀ t r, 1 ≤ t → t < T → a ≤ r → r ≤ a+n → w t r → ¬w (t+1) r)
    (cuts : ∀ r, a ≤ r → r < a+n → 1 ≤ u r ∧ u r ≤ T) :
    changes (w T) a n + 2 * total (fun r => after (losses w) T (u r) r) a n +
      total (refund w u T a) a n + incoming w u T a (a+n) =
    total (fun r => delta (w (u r)) r + 2 * after (births w) T (u r) r) a n +
      total (charge w u T a) a n + after (misses w) T (u a) a := by
  induction n with
  | zero => simp [changes, total, incoming, Nat.max_eq_left (Nat.sub_le a 1)]
  | succ n ih =>
    have prev := ih (fun t r lo hi l h => sep t r lo hi l (by omega))
      (fun r l h => cuts r l (by omega))
    have cut := cuts (a+n) (by omega) (by omega)
    have eq := edgeBalance (w:=w) (r:=a+n) cut.2 (fun t lo hi =>
      ⟨sep t (a+n) (by omega) hi (by omega) (by omega),
       sep t (a+n+1) (by omega) hi (by omega) (by omega)⟩)
    have last : incoming w u T a (a+(n+1)) =
        after (misses w) T (u (a+n)) (a+n+1) := by
      unfold incoming
      rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.max_eq_right (by omega : a ≤ a+n)]
    have diff : refund w u T a (a+n) + after (misses w) T (u (a+n)) (a+n) =
        charge w u T a (a+n) + incoming w u T a (a+n) := by
      unfold refund charge
      omega
    simp only [changes, total] at prev ⊢
    omega

private theorem missesBound (w : Nat → Word) (c n r : Nat) :
    total (fun s => misses w (s+1) r) c n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have one : misses w (c+n+1) r ≤ 1 := by unfold misses; split <;> omega
    rw [total]
    omega

private theorem afterSplit {d : Nat} (le : c ≤ d) (hi : d ≤ T) :
    after (misses w) T c r =
      total (fun s => misses w (s+1) r) c (d-c) + after (misses w) T d r := by
  unfold after
  rw [splitCost (show d-c ≤ T-c by omega), show c+(d-c)=d by omega,
    show T-c-(d-c)=T-d by omega]

/-- The total cost of changing the cut is at most its downward variation. -/
theorem chargeBound (w : Nat → Word)
    (cuts : ∀ r, a ≤ r → r < a+n → 1 ≤ u r ∧ u r ≤ T) :
    total (charge w u T a) a n ≤ total (fun r => u (max a (r-1)) - u r) a n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have prev := ih (fun r l h => cuts r l (by omega))
    have l := cuts (max a (a+n-1)) (by omega) (by omega)
    have h := cuts (a+n) (by omega) (by omega)
    rw [total, total]
    apply Nat.add_le_add prev
    unfold charge incoming
    rcases Nat.le_total (u (max a (a+n-1))) (u (a+n)) with le|le
    · rw [afterSplit le h.2]
      omega
    · rw [afterSplit le l.2]
      have cost := missesBound w (u (a+n)) (u (max a (a+n-1)) - u (a+n)) (a+n)
      omega

/-- For a nondecreasing cut the internal charges vanish. -/
theorem monotoneBalance
    (sep : ∀ t r, 1 ≤ t → t < T → a ≤ r → r ≤ a+n → w t r → ¬w (t+1) r)
    (cuts : ∀ r, a ≤ r → r < a+n → 1 ≤ u r ∧ u r ≤ T)
    (inc : ∀ r, a ≤ r → r+1 < a+n → u r ≤ u (r+1)) :
    changes (w T) a n + 2 * total (fun r => after (losses w) T (u r) r) a n +
      total (refund w u T a) a n + incoming w u T a (a+n) =
    total (fun r => delta (w (u r)) r + 2 * after (births w) T (u r) r) a n +
      after (misses w) T (u a) a := by
  have zero : total (fun r => u (max a (r-1)) - u r) a n = 0 := by
    clear sep cuts
    induction n with
    | zero => rfl
    | succ n ih =>
      have cost : u (max a (a+n-1)) ≤ u (a+n) := by
        cases n with
        | zero => simp [Nat.max_eq_left (Nat.sub_le a 1)]
        | succ n =>
          rw [← Nat.add_assoc, Nat.add_sub_cancel, Nat.max_eq_right (by omega : a ≤ a+n)]
          exact inc (a+n) (by omega) (by omega)
      rw [total, ih (fun r l h => inc r l (by omega)), Nat.sub_eq_zero_of_le cost]
  have free : total (charge w u T a) a n = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_trans (chargeBound w cuts) (Nat.le_of_eq zero))
  rw [balance sep cuts, free, Nat.add_zero]

/-- A cut advancing with the edge index costs at most the number of
remaining times on the first edge, in addition to the counted births. -/
theorem bound
    (sep : ∀ t r, 1 ≤ t → t < T → a ≤ r → r ≤ a+n → w t r → ¬w (t+1) r)
    (cuts : ∀ r, a ≤ r → r < a+n → 1 ≤ u r ∧ u r ≤ T)
    (inc : ∀ r, a ≤ r → r+1 < a+n → u r ≤ u (r+1)) :
    changes (w T) a n ≤ total (fun r => delta (w (u r)) r +
      2 * total (fun s => births w (s+1) r) (u r) (T-u r)) a n + (T-u a) := by
  have eq := monotoneBalance sep cuts inc
  have left := missesBound w (u a) (T-u a) a
  unfold after at eq
  omega

#print axioms step
#print axioms edgeBalance
#print axioms balance
#print axioms chargeBound
#print axioms monotoneBalance
#print axioms bound
end
end BCert.Window.Flux
