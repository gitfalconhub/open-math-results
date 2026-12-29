import RightEnvelope

namespace BCert.RightFlow
open Window Window.Directed Window.Runs
noncomputable section
variable {w b : Rows} {d : Test} {n s T : Nat}

/-- At the first edge the missing old unit can matter only when
the next site of the old word and the projected guard permit it. -/
theorem first {o f : Frame} {g : Gate} {p : Prop}
    (h : f.q 0 → ¬o.q 0 → g.safe 0 → p) :
    bit (carry o f g n 0) - bit (mark o n 0) ≤ bit p := by
  by_cases v : carry o f g n 0
  · by_cases u : o.q 0
    · have m : mark o n 0 := .inl ⟨v.1,u,v.2.2.1⟩
      simp [bit,v,m]
    have on := h v.2.1 u v.2.2.2
    simp [bit,v,on]
  simp [bit,v]

theorem filtered (guard : Word) (ok : sound w b d n T s)
    (base : ∀ t, s ≤ t → t < T → w (t+1) 0 → ¬w t 0 → (d t).safe 0 → guard t) :
    tally newCount w b d n T s ≤ total (fun t => bit (guard t)) s (T-s) +
      events b d n T s := by
  have h (m : Nat) (limit : s+m ≤ T) :
      total (fun t => newCount (frame w b n T t) (frame w b n T (t+1))
        (d t) n (n+(T-(t+1)))) s m ≤
      total (fun t => bit (guard t)) s m +
      total (fun t => total (fun e => bit (event b d n t e)) 0 (n+(T-(t+1)))) s m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have one (t : Nat) (lo : s ≤ t) (hi : t < T) :
          newCount (frame w b n T t) (frame w b n T (t+1)) (d t) n (n+(T-(t+1))) ≤
          bit (guard t) +
          total (fun e => bit (event b d n t e)) 0 (n+(T-(t+1))) := by
        apply Nat.add_le_add (first (base t lo hi))
        apply total_pt
        intro e _ _
        have a := cost (ok t lo hi) e
        have c : bit (signal (frame w b n T t) (frame w b n T (t+1)) (d t) n e) ≤
            bit (event b d n t e) := by
          apply smaller
          rintro (u|u)
          · exact .inl u
          have z := (begins w b n T t e).mp u
          exact .inr ⟨z.1.start,z.2⟩
        unfold gain
        omega
      have u := one (s+m) (by omega) (by omega)
      have v := ih (by omega)
      rw [total,total,total]
      omega
  by_cases le : s ≤ T
  · exact h (T-s) (by omega)
  unfold tally
  rw [show T-s=0 by omega,total]
  exact Nat.zero_le _

#print axioms first
#print axioms filtered
end
end BCert.RightFlow
