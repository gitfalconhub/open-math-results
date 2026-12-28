import RunStep

/-!
A cut chooses an observation time independently at each site,
subject to falling by zero or one when moving right. Beyond the
cut we only count a start against two zeros or a split of an old
run of ones. No extra term is needed for steps of the cut.
-/
namespace BCert.Window.Runs
open Classical
noncomputable section

def Steps (c : Nat → Nat) (T : Nat) :=
  ∀ r, 1≤c r ∧ c r≤T ∧ c (r+1)≤c r ∧ c r≤c (r+1)+1

def diag (w : Nat → Word) (c : Nat → Nat) : Word := fun r => w (c r) r

def past (w : Nat → Word) (c : Nat → Nat) (s : Nat) : Word :=
  fun r => w (max s (c r)) r

def light (w : Nat → Word) (s r : Nat) :=
  ¬w (s+1) (r-1) ∧ w (s+1) r ∧ ¬w s r

def rip (w : Nat → Word) (s r : Nat) :=
  w (s+1) (r-1) ∧ ¬w (s+1) r ∧ w s r ∧ w s (r+1)

def errorAt (w : Nat → Word) (s r : Nat) := light w s r ∨ rip w s r

def due (w : Nat → Word) (c : Nat → Nat) (s r : Nat) :=
  bit (c (r+1)≤s ∧ errorAt w s (r+1))

def boundary (w : Nat → Word) (c : Nat → Nat) (s a : Nat) :=
  bit (c a≤s ∧ w (s+1) a ∧ ¬w s a)

def charged (w : Nat → Word) (c : Nat → Nat) (a n s : Nat) :=
  boundary w c s a + total (due w c s) a n

variable {w : Nat → Word} {a n T s : Nat} {c : Nat → Nat}

theorem bit_mono {a b : Prop} (h : a → b) : bit a ≤ bit b := by
  by_cases e : a
  · simp [bit,e,h e]
  simp [bit,e]

theorem step_fee (slope : Steps c T) (w : Nat → Word) (s r : Nat) :
    fee (past w c s) (past w c (s+1)) r ≤ due w c s r := by
  unfold fee due
  apply bit_mono
  intro cost
  by_cases active : c (r+1)≤s
  · have small := slope r
    have right : c (r+2)≤c (r+1) := (slope (r+1)).2.2.1
    refine ⟨active,?_⟩
    unfold past at cost
    rw [Nat.max_eq_left (by omega : c r≤s+1),
      Nat.max_eq_left (by omega : c (r+1)≤s+1),Nat.max_eq_left active,
      Nat.max_eq_left (by omega : c (r+2)≤s)] at cost
    rcases cost with u|⟨z,off,_,q,y⟩
    · exact .inl u
    exact .inr ⟨z,off,q,y⟩
  unfold past at cost
  rw [Nat.max_eq_right (by omega : s≤c (r+1)),
    Nat.max_eq_right (by omega : s+1≤c (r+1))] at cost
  exact (cost.elim (fun u => u.2.2 u.2.1) (fun u => u.2.1 u.2.2.2.1)).elim

theorem first_fee (w : Nat → Word) (c : Nat → Nat) (s a : Nat) :
    bit (past w c (s+1) a ∧ ¬past w c s a) ≤ boundary w c s a := by
  apply bit_mono
  unfold past
  intro h
  by_cases active : c a≤s
  · rw [Nat.max_eq_left active,Nat.max_eq_left (by omega : c a≤s+1)] at h
    exact ⟨active,h⟩
  rw [Nat.max_eq_right (by omega : s≤c a),Nat.max_eq_right (by omega : s+1≤c a)] at h
  exact (h.2 h.1).elim

theorem advance (slope : Steps c T) (w : Nat → Word) (s a n : Nat) :
    runCount (past w c (s+1)) a n ≤ runCount (past w c s) a n + charged w c a n s := by
  have h := step (past w c s) (past w c (s+1)) a n
  have b := first_fee w c s a
  have e : total (fee (past w c s) (past w c (s+1))) a n ≤ total (due w c s) a n :=
    total_pt fun r _ _ => step_fee slope w s r
  unfold charged
  omega

theorem climb (slope : Steps c T) (w : Nat → Word) (a n : Nat) :
    runCount (w T) a n ≤ runCount (diag w c) a n + total (charged w c a n) 0 T := by
  have q (s : Nat) :
      runCount (past w c s) a n ≤ runCount (diag w c) a n + total (charged w c a n) 0 s := by
    induction s with
    | zero =>
      have eq : past w c 0 = diag w c := by funext r;simp [past,diag]
      rw [eq,total,Nat.add_zero]
      exact Nat.le_refl _
    | succ s ih =>
      have next := advance slope w s a n
      rw [total,Nat.zero_add]
      omega
  have endpt : past w c T=w T := by
    funext r
    exact congrArg (fun j => w j r) (Nat.max_eq_left (slope r).2.1)
  rw [←endpt]
  exact q T

theorem variation (slope : Steps c T) (w : Nat → Word) (a n : Nat) :
    changes (w T) a n + bit (w T a) + bit (w T (a+n)) ≤
      2*runCount (diag w c) a n + 2*total (charged w c a n) 0 T := by
  rw [←count_eq,←Nat.mul_add]
  exact Nat.mul_le_mul_left 2 (climb slope w a n)

#print axioms step_fee
#print axioms advance
#print axioms climb
#print axioms variation
end
end BCert.Window.Runs
