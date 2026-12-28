import Stair

/-!
The first admissible cut after all flagged cells in a rectangle.
An alert at (s,u) lifts the cut through s+1 to its left, and the
required height decreases by one for each step to its right.
-/
namespace BCert.Window.Runs
open Classical
noncomputable section

def cone (s u r : Nat) := s+1-(r-u)

def span (p : Nat → Word) (s r : Nat) : Nat → Nat
  | 0 => 1
  | b+1 => max (span p s r b) (if p s b then cone s b r else 1)

def cover (p : Nat → Word) (b : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | T+1, r => max (cover p b T r) (span p T r b)

def Admits (p : Nat → Word) (b T : Nat) (c : Nat → Nat) :=
  ∀ s u, s<T → u<b → p s u → s<c u

variable {p : Nat → Word} {s u r b T : Nat} {c : Nat → Nat}

theorem span_bound : 1≤span p s r b ∧ span p s r b≤s+1 ∧
    span p s (r+1) b≤span p s r b ∧ span p s r b≤span p s (r+1) b+1 := by
  induction b with
  | zero => simp [span]
  | succ b ih =>
    simp only [span,cone]
    split <;> omega

theorem cover_bound : 1≤cover p b T r ∧ cover p b T r≤max 1 T ∧
    cover p b T (r+1)≤cover p b T r ∧ cover p b T r≤cover p b T (r+1)+1 := by
  induction T with
  | zero => simp [cover]
  | succ T ih =>
    have q := span_bound (p:=p) (s:=T) (r:=r) (b:=b)
    have e := span_bound (p:=p) (s:=T) (r:=r+1) (b:=b)
    simp only [cover]
    omega

theorem cover_steps (p : Nat → Word) (b : Nat) (hT : 1≤T) : Steps (cover p b T) T := by
  intro r
  have h := cover_bound (p:=p) (b:=b) (T:=T) (r:=r)
  rw [Nat.max_eq_right hT] at h
  exact h

theorem span_above (lt : u<b) (hit : p s u) : s<span p s u b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [span]
    by_cases e : u=b
    · subst b
      rw [if_pos hit]
      unfold cone
      omega
    have := ih (by omega)
    omega

theorem cover_admits (p : Nat → Word) (b T : Nat) : Admits p b T (cover p b T) := by
  intro s u st ub hit
  induction T with
  | zero => omega
  | succ T ih =>
    rw [cover]
    by_cases e : T=s
    · subst T
      have := span_above ub hit
      omega
    have := ih (by omega)
    omega

theorem slope_distance (d : Steps c T) (u r : Nat) : c u≤c r+(r-u) := by
  by_cases dir : u≤r
  · induction dir with
    | refl => omega
    | @step k le ih =>
      have ok : u≤k := le
      have := d k
      rw [Nat.succ_eq_add_one]
      omega
  have h : r≤u := by omega
  clear dir
  induction h with
  | refl => omega
  | @step k le ih =>
    have ok : r≤k := le
    have := d k
    rw [Nat.succ_eq_add_one]
    omega

theorem cover_le (slope : Steps c T) (safe : Admits p b T c) (r : Nat) :
    cover p b T r≤c r := by
  have pass (s : Nat) (lt : s<T) (u : Nat) (le : u≤b) : span p s r u≤c r := by
    induction u with
    | zero => exact (slope r).1
    | succ u ih =>
      have small := ih (by omega)
      rw [span]
      split
      · rename_i hit
        have up := safe s u lt le hit
        have stretch := slope_distance slope u r
        unfold cone
        omega
      have := (slope r).1
      omega
  have ga (q : Nat) (le : q≤T) : cover p b q r≤c r := by
    induction q with
    | zero => exact (slope r).1
    | succ q ih =>
      have a := ih (by omega)
      have z := pass q le b (Nat.le_refl b)
      rw [cover]
      omega
  exact ga T (Nat.le_refl T)

#print axioms cover_steps
#print axioms cover_admits
#print axioms slope_distance
#print axioms cover_le
end
end BCert.Window.Runs
