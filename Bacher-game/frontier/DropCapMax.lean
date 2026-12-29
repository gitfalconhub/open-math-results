import DropCapRise
import DropCapBound

/-!
Two scores indexed by the last bit retain the largest variation
consistent with both upstream signed tests. Scores are shifted by
one so that zero can represent an unreachable bit.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Early Progression
open BCert.Window (Word changes delta total)
open scoped Classical
noncomputable section
variable {L : Set Pos} {k a n r t : ℕ}

structure Result where
  low : ℕ
  high : ℕ

def keep (h : Prop) (c : ℕ) := if h then c else 0

def bump (h : Prop) (c : ℕ) := keep (h ∧ 0<c) (c+1)

def scores (v : Caps) (up : Word) (a : ℕ) : ℕ → Result
  | 0 => ⟨keep (v.zero a) 1,keep (v.one a) 1⟩
  | n+1 =>
    let q := scores v up a n
    ⟨keep (v.zero (a+n+1)) (max q.low (bump (v.drop (a+n)) q.high)),
     keep (v.one (a+n+1)) (max q.high (bump (up (a+n)) q.low))⟩

def scoreBound (v : Caps) (up : Word) (a n : ℕ) :=
  let q := scores v up a n
  max q.low q.high - 1

theorem bump_ok {h : Prop} {b c : ℕ} (e : h) (le : b+1 ≤ c) :
    b+1+1 ≤ bump h c := by
  have z : 0<c := by omega
  simp [bump,keep,e,z,le]

theorem scores_ok {v : Caps} {up w : Word}
    (s : SoundCaps k v w)
    (good : ∀ r, 1 ≤ r → r+1<k → ¬w r → w (r+1) → up r)
    (ha : 1 ≤ a) (fit : a+n < k) :
    (¬w (a+n) → changes w a n + 1 ≤ (scores v up a n).low) ∧
    (w (a+n) → changes w a n + 1 ≤ (scores v up a n).high) := by
  induction n with
  | zero =>
    constructor
    · intro h
      simp [scores,changes,total,keep,s.zero a fit h]
    intro h
    simp [scores,changes,total,keep,s.one a fit h]
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    have eq : changes w a (n+1)=changes w a n + delta w (a+n) := rfl
    rw [eq,←Nat.add_assoc,scores]
    dsimp only
    constructor
    · intro off
      rw [keep,if_pos (s.zero (a+n+1) fit off)]
      by_cases prev : w (a+n)
      · have d := s.drop (a+n) (by omega) fit ⟨prev,off⟩
        rw [show delta w (a+n)=1 by simp [delta,prev,off]]
        exact le_trans (bump_ok d (hi prev)) (le_max_right _ _)
      rw [show delta w (a+n)=0 by simp [delta,prev,off],Nat.add_zero]
      exact le_trans (lo prev) (le_max_left _ _)
    intro on
    rw [keep,if_pos (s.one (a+n+1) fit on)]
    by_cases prev : w (a+n)
    · rw [show delta w (a+n)=0 by simp [delta,prev,on],Nat.add_zero]
      exact le_trans (hi prev) (le_max_left _ _)
    have u := good (a+n) (by omega) fit prev on
    rw [show delta w (a+n)=1 by simp [delta,prev,on]]
    exact le_trans (bump_ok u (lo prev)) (le_max_right _ _)

theorem score_changes (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (ha : 1 ≤ a) (fit : a+n < k) :
    changes (Travel.sample L k t) a n ≤
      scoreBound (caps L k t) (rising L k t) a n := by
  have h := scores_ok (up:=rising L k t) (caps_sound law hk ht)
    (fun _ hr f => rising_sound law hk ht hr f) ha fit
  unfold scoreBound
  dsimp only
  by_cases on : Travel.sample L k t (a+n)
  · have := h.2 on
    omega
  have := h.1 on
  omega

theorem score_physical (law : IsPSet L) (hk : 5 ≤ k)
    (ha : 1 ≤ a) (fit : a+n < k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤
      scoreBound (caps L k (horizon k)) (rising L k (horizon k)) a n := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  exact score_changes law hk (by unfold horizon; omega) ha fit

#print axioms scores_ok
#print axioms score_changes
#print axioms score_physical
end
end BCert.Row12.Falling
