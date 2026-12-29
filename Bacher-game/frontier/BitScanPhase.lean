import BitScanLabel
namespace BCert.BitScan
open Window Classical
noncomputable section

/-- Phase relative to a perfectly alternating word. -/
def phase (w : Word) (a : ℕ) : Prop :=
  if a%2=0 then w a else ¬w a

def signed (x : Tag) (a : ℕ) : Tag := if a%2=0 then x else opp x

def clash (f : ℕ → Tag) (a b : ℕ) : Prop :=
  (signed (f a) a).root=(signed (f b) b).root ∧
  (signed (f a) a).flip≠(signed (f b) b).flip

def fits (f : ℕ → Tag) (w : Word) : Prop :=
  ∃ v : Word, ∀ a, read v (f a) ↔ w a

theorem phaseDiff {f : ℕ → Tag} {w : Word} {a b : ℕ}
    (h : fits f w) (p : clash f a b) : ¬(phase w a ↔ phase w b) := by
  obtain ⟨v,h⟩ := h
  have r : ∀ j, phase w j ↔ read v (signed (f j) j) := by
    intro j
    unfold phase signed
    split
    · exact (h j).symm
    rw [oppEq,h]
  rw [r a,r b,link v p.1]
  exact p.2

theorem phaseStep (w : Word) (a : ℕ) (h : delta w a=1) :
    phase w a ↔ phase w (a+1) := by
  have e : ¬(w a ↔ w (a+1)) := by
    intro same
    simp [delta,same] at h
  unfold phase
  by_cases z : a%2=0
  · rw [if_pos z,if_neg (by omega)]
    tauto
  rw [if_neg z,if_pos (by omega)]
  tauto

theorem saturation (w : Word) (a n : ℕ) :
    changes w a n ≤ n ∧ (changes w a n = n → (phase w a ↔ phase w (a+n))) := by
  induction n with
  | zero => exact ⟨le_rfl,fun _ => Iff.rfl⟩
  | succ n ih =>
    have d : delta w (a+n)≤1 := by unfold delta;split <;> omega
    have eq : changes w a (n+1) = changes w a n + delta w (a+n) := rfl
    refine ⟨by omega, fun h => ?_⟩
    exact (ih.2 (by omega)).trans (phaseStep w (a+n) (by omega))

/-- A certificate uses as many disjoint edge intervals as desired.
    Their endpoints may coincide. -/
inductive Saved (f : ℕ → Tag) : ℕ → ℕ → ℕ → Prop
  | free (a n : ℕ) : Saved f a n 0
  | hit {a n : ℕ} : clash f a (a+n) → Saved f a n 1
  | join {a n m c d : ℕ} : Saved f a n c → Saved f (a+n) m d → Saved f a (n+m) (c+d)

theorem upper {f : ℕ → Tag} {w : Word} {a n r : ℕ}
    (h : fits f w) (cert : Saved f a n r) : changes w a n + r ≤ n := by
  induction cert with
  | free a n => exact (saturation w a n).1
  | @hit a n q =>
    have p := saturation w a n
    have bad := phaseDiff h q
    have neq : changes w a n ≠ n := fun eq => bad (p.2 eq)
    omega
  | @join a n m c d _ _ left right =>
    unfold changes at *
    rw [splitCost (by omega : n≤n+m),Nat.add_sub_cancel_left]
    omega

#print axioms phaseDiff
#print axioms phaseStep
#print axioms saturation
#print axioms upper
end
end BCert.BitScan
