import RunEnvelope

namespace BCert.Window.Runs
open Classical
noncomputable section

variable {w : Nat → Word} {a n T s : Nat} {c : Nat → Nat}

theorem total_nil {f : Nat → Nat}
    (zero : ∀ i, a≤i → i<a+n → f i=0) : total f a n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have past := ih (fun i lo hi => zero i lo (by omega))
    rw [total,past,zero _ (by omega) (by omega)]

theorem clipped
    (start : ∀ s, c a≤s → s<T → w (s+1) a → w s a)
    (inside : ∀ s r, a<r → r≤a+n → c r≤s → s<T → ¬errorAt w s r) :
    total (charged w c a n) 0 T = 0 := by
  apply total_nil
  intro s _ tail
  have lt : s<T := by omega
  have empty : total (due w c s) a n=0 := by
    apply total_nil
    intro r lo up
    exact if_neg (fun e => inside s (r+1) (by omega) up e.1 lt e.2)
  have first : boundary w c s a=0 :=
    if_neg (fun h => h.2.2 (start s h.1 lt h.2.1))
  unfold charged
  rw [empty,first]

theorem monotone (slope : Steps c T)
    (start : ∀ s, c a≤s → s<T → w (s+1) a → w s a)
    (inside : ∀ s r, a<r → r≤a+n → c r≤s → s<T → ¬errorAt w s r) :
    runCount (w T) a n ≤ runCount (diag w c) a n := by
  have z := climb slope w a n
  rwa [clipped start inside,Nat.add_zero] at z

#print axioms clipped
#print axioms monotone
end
end BCert.Window.Runs
