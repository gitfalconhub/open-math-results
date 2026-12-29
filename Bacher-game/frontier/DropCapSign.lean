import DropCapMax

/-!
A signed variation bound without unary tests, cut positions or
two terminal scores. Each edge offering a sign contributes one.
Consecutive single-sign offers lose one if their prescribed signs
are incompatible with alternation through intervening double offers.
Edges offering neither sign are ignored altogether.
-/
namespace BCert.Row12.Falling.Parity
open BCert.Row12.Warm Travel Early Progression
open BCert.Window (Word changes delta)
open scoped Classical
noncomputable section
variable {L : Set Pos} {k a n r t : ℕ}

/-- After some offers this is the endpoint predicted by alternating
changes. A double offer reverses it. A single offer fixes it. -/
inductive Tip
| free | low | high
deriving DecidableEq

def turn : Tip → Tip
  | .free => .free
  | .low => .high
  | .high => .low

def update (s : Tip) (u d : Prop) : Tip :=
  if u then if d then turn s else .high
  else if d then .low else s

def conflict (s : Tip) (u d : Prop) : ℕ :=
  if (u ∧ ¬d ∧ s=.high) ∨ (d ∧ ¬u ∧ s=.low) then 1 else 0

def offer (u d : Prop) : ℕ := if u ∨ d then 1 else 0

def penalty (s : Tip) (x : Prop) : ℕ :=
  if (s=.high ∧ ¬x) ∨ (s=.low ∧ x) then 1 else 0

def tip (u d : Word) (a : ℕ) : ℕ → Tip
  | 0 => .free
  | j+1 => update (tip u d a j) (u (a+j)) (d (a+j))

def conflicts (u d : Word) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => conflicts u d a j + conflict (tip u d a j) (u (a+j)) (d (a+j))

def offers (u d : Word) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => offers u d a j + offer (u (a+j)) (d (a+j))

theorem local_step (s : Tip) {x y u d : Prop}
    (rise : ¬x → y → u) (fall : x → ¬y → d) :
    (if x ↔ y then 0 else 1) + penalty (update s u d) y + conflict s u d ≤
      penalty s x + offer u d := by
  cases s <;> by_cases a : x <;> by_cases b : y <;>
    by_cases c : u <;> by_cases e : d <;>
      simp_all [update,turn,conflict,offer,penalty]

theorem sign_budget {w u d : Word}
    (up : ∀ r, a ≤ r → r<a+n → ¬w r → w (r+1) → u r)
    (down : ∀ r, a ≤ r → r<a+n → w r → ¬w (r+1) → d r) :
    changes w a n + penalty (tip u d a n) (w (a+n)) + conflicts u d a n ≤
      offers u d a n := by
  induction n with
  | zero => simp [changes,Window.total,tip,penalty,conflicts,offers]
  | succ n ih =>
    have b := ih (fun r f g => up r f (by omega)) (fun r f g => down r f (by omega))
    have x := local_step (tip u d a n)
      (up (a+n) (by omega) (by omega)) (down (a+n) (by omega) (by omega))
    change delta w (a+n) + _ + _ ≤ _ at x
    rw [show changes w a (n+1) = changes w a n + delta w (a+n) by rfl,
       ←Nat.add_assoc,tip,conflicts,offers]
    omega

theorem sign_changes (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    changes (Travel.sample L k t) a n + conflicts (rising L k t) (caps L k t).drop a n ≤
      offers (rising L k t) (caps L k t).drop a n := by
  have h := sign_budget (a:=a) (n:=n) (w:=Travel.sample L k t)
    (u:=rising L k t) (d:=(caps L k t).drop)
    (fun _ _ _ => rising_sound law hk ht (by omega) (by omega))
    (fun r _ _ x y => (caps_sound law hk ht).drop r (by omega) (by omega) ⟨x,y⟩)
  omega

theorem sign_physical (law : IsPSet L) (hk : 5 ≤ k)
    (ha : 1 ≤ a) (fit : a+n < k) :
    let u := rising L k (horizon k)
    let d := (caps L k (horizon k)).drop
    Ends.edges (Ends.atHeap L k) a (a+n) + conflicts u d a n ≤ offers u d a n := by
  dsimp only
  rw [Powers.actualCount law hk ha]
  exact sign_changes law hk (by unfold horizon; omega) ha fit

#print axioms local_step
#print axioms sign_budget
#print axioms sign_changes
#print axioms sign_physical
end
end BCert.Row12.Falling.Parity
