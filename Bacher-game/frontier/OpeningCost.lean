import DoubleZero

/-! A 0,0,1 cannot overlap another 0,0,1. We count only endings
on the relevant edges, also allowing an initial incomplete block. -/
namespace BCert.Advance.Fast
open BCert.Window BCert.Window.Runs Classical
noncomputable section
variable {v w g : Word} {a n r stop : Nat}

def charge (g : Word) (r : Nat) := bit (opening g (r+1))
def openings (g : Word) (a n : Nat) := total (charge g) a n

theorem bit_le (v : Prop) : bit v ≤ 1 := by unfold bit;split <;> omega

theorem charge_le (g : Word) (r : Nat) : charge g r ≤ 1 := bit_le _

theorem count_openings (g : Word) (a n : Nat) : 3*openings g a n ≤ n+2 := by
  induction n using Nat.strongRecOn with
  | ind j ih =>
    unfold openings at *
    cases j with
    | zero => simp [total]
    | succ n =>
      have prev := ih n (by omega)
      rw [total]
      by_cases last : opening g (a+n+1)
      · have u := charge_le g (a+n)
        cases n with
        | zero => simp only [total];omega
        | succ m =>
          have x : charge g (a+m)=0 := by
            have off : ¬opening g (a+m+1) :=
              fun h => last.2.1 (by rw [show a+m.succ+1-1=a+m+1 by omega];exact h.2.2)
            simp [charge,bit,off]
          rw [total,x]
          cases m with
          | zero => simp only [total];omega
          | succ l =>
            have y : charge g (a+l)=0 := by
              have off : ¬opening g (a+l+1) :=
                fun h => last.1 (by rw [show a+l.succ.succ+1-2=a+l+1 by omega];exact h.2.2)
              simp [charge,bit,off]
            have b := ih l (by omega)
            rw [total,y];omega
      have : charge g (a+n) = 0 := by simp [charge,bit,last]
      omega

theorem clip (none : ∀ x≥stop, ¬g (x+1)) (start : a≤stop) (fit : stop≤a+n) :
    openings g a n = openings g a (stop-a) := by
  unfold openings
  rw [splitCost (l:=stop-a) (by omega : stop-a ≤ n)]
  suffices z : ∀ t, total (charge g) (a+(stop-a)) t=0 by rw [z,Nat.add_zero]
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have off : ¬opening g (a+(stop-a)+t+1) := fun h => none _ (by omega) h.2.2
    rw [total,ih]
    simp [charge,bit,off]

theorem rises_cost (tr : ∀ r, a≤r → r<a+n → ¬v r → v (r+1) →
      (¬w r ∧ w (r+1)) ∨ opening g (r+1)) :
    total (rising v) a n ≤ total (rising w) a n + openings g a n := by
  unfold openings
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have prev := ih fun r l h => tr r l (by omega)
    rw [total,total,total]
    have step : rising v (a+n) ≤ rising w (a+n)+charge g (a+n) := by
      by_cases new : ¬v (a+n) ∧ v (a+n+1)
      · rcases tr (a+n) (by omega) (by omega) new.1 new.2 with old|hit
        · have : rising w (a+n)=1 := by simp only [rising,bit,if_pos old]
          have : rising v (a+n)≤1 := bit_le _
          omega
        have : charge g (a+n)=1 := by simp only [charge,bit,if_pos hit]
        have : rising v (a+n)≤1 := bit_le _
        omega
      have : rising v (a+n)=0 := by simp only [rising,bit,if_neg new]
      omega
    omega

theorem opening_cost (tr : ∀ r, a≤r → r<a+n → ¬v r → v (r+1) →
      (¬w r ∧ w (r+1)) ∨ opening g (r+1)) :
    changes v a n + bit (w a) + bit (v (a+n)) ≤
    changes w a n + bit (v a) + bit (w (a+n)) + 2*openings g a n := by
  have u := count_eq v a n
  have t := count_eq w a n
  have z := rises_cost tr
  unfold runCount at *
  omega

theorem whole_cost (fit : a≤n+1) (ha : 1≤a)
    (tr : ∀ r, a≤r → r<n+1 → ¬v r → v (r+1) →
      (¬w r ∧ w (r+1)) ∨ opening g (r+1))
    (up : w (n+1) → v (n+1)) :
    changes v 1 n ≤ changes w 1 n + 2*openings g a (n+1-a) + a := by
  have e := opening_cost (a:=a) (n:=n+1-a) (v:=v) (w:=w) (g:=g)
    (fun r lo hi => tr r lo (by omega))
  rw [show a+(n+1-a)=n+1 by omega] at e
  have h : bit (w (n+1)) ≤ bit (v (n+1)) := by
    by_cases t : w (n+1)
    · simp [bit,t,up t]
    simp [bit,t]
  have z : ∀ t, total (delta v) 1 t ≤ t := by
    intro t
    induction t with
    | zero => simp [total]
    | succ t ih =>
      rw [total]
      have d : delta v (1+t) ≤ 1 := by unfold delta;split <;> omega
      omega
  have w' := z (a-1)
  have one := bit_le (v a)
  unfold changes at e ⊢
  rw [splitCost (l:=a-1) (by omega : a-1≤n),splitCost (c:=delta w) (l:=a-1) (by omega : a-1≤n),
      show 1+(a-1)=a by omega,show n-(a-1)=n+1-a by omega]
  omega

#print axioms count_openings
#print axioms clip
#print axioms opening_cost
#print axioms whole_cost
end
end BCert.Advance.Fast
