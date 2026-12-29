import RightTime

/-! The unfiltered price can be read using just the initial word,
one temporal boundary, and the preceding physical row. -/
namespace BCert.RightFlow
open Window Window.Directed Window.Runs
noncomputable section

def seed (w b : Rows) (n T s : Nat) :=
  total (fun e => bit ((e < n ∧ dropAt (w s) e) ∨ spark b s e)) 0 (n+(T-s))

def freshRise (b : Rows) (t e : Nat) :=
  spark b (t+1) e ∧ ¬ spark b t (e+1)

def event (b : Rows) (d : Test) (n t e : Nat) :=
  (e<n ∧ (d t).fee e) ∨ freshRise b t e

def boundary (w : Rows) (s T : Nat) :=
  total (fun t => bit (¬ w t 0 ∧ w (t+1) 0)) s (T-s)

def events (b : Rows) (d : Test) (n T s : Nat) :=
  total (fun t => total (fun e => bit (event b d n t e)) 0 (n+(T-(t+1)))) s (T-s)

theorem smaller {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases a : p
  · simp [bit,a,h a]
  simp [bit,a]

theorem start_bound (w b : Rows) (n T s : Nat) :
    count w b n T s ≤ seed w b n T s := by
  apply total_pt
  intro e _ _
  exact smaller (fun h => h.imp id trail.start)

theorem price_bound (w b : Rows) (d : Test) (n T s : Nat) :
    tally price w b d n T s ≤ boundary w s T + events b d n T s := by
  have h (m : Nat) :
      total (fun t => price (frame w b n T t) (frame w b n T (t+1))
        (d t) n (n+(T-(t+1)))) s m ≤
      total (fun t => bit (¬ w t 0 ∧ w (t+1) 0)) s m +
      total (fun t => total (fun e => bit (event b d n t e)) 0 (n+(T-(t+1)))) s m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have one (t : Nat) :
          price (frame w b n T t) (frame w b n T (t+1)) (d t) n (n+(T-(t+1))) ≤
          bit (¬ w t 0 ∧ w (t+1) 0) +
          total (fun e => bit (event b d n t e)) 0 (n+(T-(t+1))) := by
        apply Nat.add_le_add (Nat.le_refl _)
        apply total_pt
        intro e _ _
        apply smaller
        intro u
        rcases u with v|v
        · exact .inl v
        have z := (begins w b n T t e).mp v
        exact .inr ⟨z.1.start,z.2⟩
      have u := one (s+m)
      rw [total,total,total]
      omega
  exact h (T-s)

theorem few_boundary (w : Rows) (s T : Nat) (fit : s ≤ T) :
    2 * boundary w s T + bit (w s 0) ≤ (T-s) + bit (w T 0) := by
  have pair (m : Nat) :
      2 * total (fun t => bit (¬ w t 0 ∧ w (t+1) 0)) s m + bit (w s 0) ≤
        m + bit (w (s+m) 0) := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      have a : 2 * bit (¬ w (s+m) 0 ∧ w (s+m+1) 0) + bit (w (s+m) 0) ≤
          1 + bit (w (s+m+1) 0) := by
        by_cases p : w (s+m) 0 <;> by_cases q : w (s+m+1) 0 <;> simp [bit,p,q]
      rw [total,←Nat.add_assoc s m 1]
      omega
  have a := pair (T-s)
  rwa [Nat.add_sub_of_le fit] at a

theorem raw (w b : Rows) (d : Test) (n T s : Nat) (lo : s ≤ T)
    (ok : sound w b d n T s) :
    changes (w T) 0 n + bit (w T 0) + 2 * tally unused w b d n T s ≤
      2 * (seed w b n T s + boundary w s T + events b d n T s) + bit (w T n) := by
  have h := signed_variation ok lo
  have init := start_bound w b n T s
  have p := price_bound w b d n T s
  omega

#print axioms start_bound
#print axioms price_bound
#print axioms few_boundary
#print axioms raw
end
end BCert.RightFlow
