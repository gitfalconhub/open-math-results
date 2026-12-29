import FirstPulse

namespace BCert.Advance.Fast
open BCert.Window BCert.Window.Runs Classical
variable {v w u : Word} {a n s i b : Nat} {L : Field}

theorem one_pass (keep : ∀ j k, a≤j → j<k → k≤a+n → v j → v k → v (k-1)) :
    runCount v a n ≤ 1 := by
  have no : ∀ t≤n, ¬v a → (∀ r, a≤r → r≤a+t → ¬v r) →
      runCount v a t=0 := by
    intro t ht x h
    induction t with
    | zero => simp [runCount,bit,total,x]
    | succ t ih =>
      have q := ih (by omega) (fun r lo hi => h r lo (by omega))
      have z : rising v (a+t)=0 := by
        have y := h (a+t+1) (by omega) (by omega)
        simp [rising,bit,y]
      unfold runCount at q ⊢
      rw [total,z,Nat.add_zero]
      exact q
  have bound : ∀ t≤n, runCount v a t≤1 := by
    intro t ht
    induction t with
    | zero => simpa [runCount,total] using bit_le (v a)
    | succ t ih =>
      have base := ih (by omega)
      have eq : runCount v a (t+1)=runCount v a t + rising v (a+t) := by
        unfold runCount;rw [total,Nat.add_assoc]
      rw [eq]
      by_cases h : ¬v (a+t) ∧ v (a+t+1)
      · have off : ∀ r, a≤r → r≤a+t → ¬v r := by
          intro r hr hu yes
          have j := keep r (a+t+1) hr (by omega) (by omega) yes h.2
          exact h.1 j
        have z := no t (by omega) (off a (by omega) (by omega)) off
        have o : rising v (a+t) ≤ 1 := bit_le _
        omega
      have o : rising v (a+t)=0 := by simp only [rising,bit,if_neg h]
      omega
  exact bound n (Nat.le_refl _)

theorem overlay_cost (eq : ∀ r, a≤r → r≤a+n → (u r ↔ w r ∨ v r)) :
    changes u a n ≤ changes w a n + changes v a n := by
  induction n with
  | zero => simp [changes,total]
  | succ t ih =>
    have earlier := ih (fun r l h => eq r l (by omega))
    have step : delta u (a+t) ≤ delta w (a+t)+delta v (a+t) := by
      unfold delta
      rw [eq (a+t) (by omega) (by omega),eq (a+t+1) (by omega) (by omega)]
      by_cases x : v (a+t) <;> by_cases y : v (a+t+1) <;>
        by_cases c : w (a+t) <;> by_cases d : w (a+t+1) <;>
          simp [x,y,c,d]
    unfold changes at earlier ⊢
    rw [total,total,total];omega

theorem Third.two (p : Third L i b) (R : Laws L)
    (ha : 1≤a) (fit : 2*(a+n)<i) :
    changes (endRead L i b) a n + bit (setAt L i b a) + bit (setAt L i b (a+n)) ≤
      changes (endRead L i (b-2)) a n + 2 := by
  have one := one_pass (v:=setAt L i b) (a:=a) (n:=n) (by
    intro j k lo lt hi v w
    exact p.lock R (by omega) lt (by omega) (p.toTop.lit R (by omega) (by omega) v) w)
  have cost := overlay_cost (u:=endRead L i b) (w:=endRead L i (b-2))
    (v:=setAt L i b) (a:=a) (n:=n) (fun r l h => p.clean R (by omega) (by omega))
  have := count_eq (setAt L i b) a n
  omega

#print axioms one_pass
#print axioms overlay_cost
#print axioms Third.two
end BCert.Advance.Fast
