import DropPair

/-!
A repeated 10 pattern at a later even sample is inherited from the
earlier sample or needs a signal from the preceding physical row.
All the tests concern only row 2k-1. There is no upper time limit.
-/
namespace BCert.Row12.Falling
open Travel BCert.Row12.Warm Crossing
open BCert.Second.Gap (odd)
open BCert.Second.Falling (force leading following)
variable {L : Set Pos} {k j r a n t u : ℕ}

def edge (w : ℕ → Prop) (r : ℕ) := w r ∧ ¬w (r+1)

/-- The n adjacent copies of 10 starting at site a. -/
def repeated (w : ℕ → Prop) (a n : ℕ) :=
  ∀ t, t < n → edge w (a+2*t)

/-- Either of two rises, exactly at a tested falling edge. -/
def mark (L : Set Pos) (k j r : ℕ) :=
  BCert.Second.Falling.signal (field L) (2*k) (mid k j r)

/-- Only the very first left site has this test. -/
def extra (L : Set Pos) (k j a : ℕ) :=
  BCert.Second.Falling.boundary (field L) (2*k) (mid k j a)

/-- A disjunction, with no terms from the new word. -/
def cost (L : Set Pos) (k j a n : ℕ) :=
  (0 < n ∧ extra L k j a) ∨ ∃ t, t < n ∧ mark L k j (a+2*t)

/-- The extreme left site r=1 uses the first open column. -/
theorem left_gate (hr : 1 ≤ r) (fit : r < k) :
    ((mid k j r-2)/(2*k))%2=1 := by
  rw [mid,show 2*k*(2*j+1)+2*r-2=2*k*(2*j+1)+(2*r-2) by omega,
      Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega)]
  omega

theorem force_game (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r+1 < k)
    (h : edge (Travel.sample L k (j+1)) r) (free : ¬mark L k j r) :
    E L (2*k) (mid k j (r+1)) ∧ odd (field L) (2*k) (mid k j r) ∧
      ¬Travel.sample L k j (r+1) := by
  have b := band_ok hk hj hr (by omega : r<k)
  have b' := band_ok hk hj (by omega : 1≤r+1) fit
  rw [step_mid] at b'
  simp only [edge,←out_eq L k j,step_mid] at h
  rw [←old_eq L k j,step_mid]
  exact force (secondLaws law) (Powers.dRule law) (by omega) b b' h.1 h.2 free

theorem start_game (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r < k)
    (on : Travel.sample L k (j+1) r) (z : odd (field L) (2*k) (mid k j r))
    (free : ¬extra L k j r) : Travel.sample L k j r := by
  rw [←old_eq L k j]
  rw [←out_eq L k j] at on
  exact leading (secondLaws law) (band_ok hk hj hr fit) (left_gate hr fit) on z free

theorem next_game (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r+1 < k)
    (off : ¬Travel.sample L k (j+1) r) (on : Travel.sample L k (j+1) (r+1))
    (z : odd (field L) (2*k) (mid k j (r+1))) (m : E L (2*k) (mid k j r)) :
    Travel.sample L k j (r+1) := by
  have b := band_ok hk hj hr (by omega : r<k)
  have b' := band_ok hk hj (by omega : 1≤r+1) fit
  rw [step_mid] at b' z
  rw [←old_eq L k j,step_mid]
  rw [←out_eq L k j] at off
  rw [←out_eq L k j,step_mid] at on
  exact following (secondLaws law) b b' off on z m

/-- On two consecutive good drops, the second drop pulls back
independently of the leftmost guard. -/
theorem next_edge (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r+3 < k)
    (l : edge (Travel.sample L k (j+1)) r)
    (h : edge (Travel.sample L k (j+1)) (r+2))
    (first : ¬mark L k j r) (last : ¬mark L k j (r+2)) :
    edge (Travel.sample L k j) (r+2) := by
  have m := (force_game law hk hj hr (by omega) l first).1
  obtain ⟨_,z,off⟩ := force_game law hk hj (by omega) (by omega) h last
  exact ⟨next_game law hk hj (by omega : 1≤r+1) (by omega) l.2 h.1 z m,off⟩

theorem step (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (ha : 1 ≤ a) (fit : a+2*n ≤ k)
    (h : repeated (Travel.sample L k (j+1)) a n) (free : ¬cost L k j a n) :
    repeated (Travel.sample L k j) a n := by
  have good (t : ℕ) (ht : t<n) : ¬mark L k j (a+2*t) :=
    fun z => free (.inr ⟨t,ht,z⟩)
  intro t ht
  cases t with
  | zero =>
    have l : edge (Travel.sample L k (j+1)) a := h 0 ht
    obtain ⟨_,z,off⟩ := force_game law hk hj ha (by omega) l (good 0 ht)
    exact ⟨start_game law hk hj ha (by omega) l.1 z (fun s => free (.inl ⟨ht,s⟩)),off⟩
  | succ s =>
    have e := h (s+1) ht
    have u := good (s+1) ht
    rw [show a+2*(s+1)=a+2*s+2 by omega] at e u ⊢
    exact next_edge law hk hj (by omega) (by omega) (h s (by omega)) e (good s (by omega)) u

theorem last_change {w c : ℕ → Prop} (le : t ≤ u)
    (back : ∀ j, t ≤ j → w (j+1) → ¬c j → w j) (h : w u) :
    (∀ v, t ≤ v → v ≤ u → w v) ∨
      ∃ j, t ≤ j ∧ j < u ∧ c j ∧ ¬w j ∧ ∀ v, j < v → v ≤ u → w v := by
  induction le with
  | refl =>
    left
    intro v hv hu
    rwa [show v=t by omega]
  | @step b up ih =>
    by_cases old : w b
    · rcases ih old with all | ⟨s,lb,ub,paid,miss,rest⟩
      · left
        intro v hv hu
        by_cases small : v≤b
        · exact all v hv small
        rwa [show v=b+1 by omega]
      right
      refine ⟨s,lb,by omega,paid,miss,?_⟩
      intro v hv hu
      by_cases small : v≤b
      · exact rest v hv small
      rwa [show v=b+1 by omega]
    right
    refine ⟨b,up,by omega,?_,old,?_⟩
    · exact Classical.byContradiction (fun free =>
        old (back b up h free))
    intro v hv hu
    rwa [show v=b+1 by omega]

/-- Only the last creation is needed. The complete alternating block
then persists unchanged to the terminal reading. -/
theorem latest (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+2*n ≤ k)
    (h : repeated (Travel.sample L k u) a n) :
    (∀ v, t ≤ v → v ≤ u → repeated (Travel.sample L k v) a n) ∨
      ∃ j, t ≤ j ∧ j < u ∧ cost L k j a n ∧ ¬repeated (Travel.sample L k j) a n ∧
        ∀ v, j < v → v ≤ u → repeated (Travel.sample L k v) a n := by
  exact last_change (w:=fun v => repeated (Travel.sample L k v) a n)
    (c:=fun j => cost L k j a n) le
    (fun _ up => step law hk (Nat.le_trans ht up) ha fit) h

#print axioms force_game
#print axioms next_edge
#print axioms step
#print axioms latest
end BCert.Row12.Falling
