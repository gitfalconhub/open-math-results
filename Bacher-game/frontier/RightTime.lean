import RightTrail

namespace BCert.RightFlow
open Window Window.Runs Window.Directed
noncomputable section

abbrev Test := Nat → Gate

/-- Sum a transition statistic over the shrinking interval. -/
def tally (f : Frame → Frame → Gate → Nat → Nat → Nat)
    (w b : Rows) (d : Test) (n T s : Nat) :=
  total (fun t => f (frame w b n T t) (frame w b n T (t+1)) (d t) n (n+(T-(t+1))))
    s (T-s)

def sound (w b : Rows) (d : Test) (n T s : Nat) :=
  ∀ t, s ≤ t → t < T →
    Valid (frame w b n T t) (frame w b n T (t+1)) (d t) n

variable {w b : Rows} {d : Test} {n T s : Nat}

theorem exact_count (w b : Rows) (d : Test) (n : Nat) (lo : s ≤ T) :
    drops (w T) 0 n + tally unused w b d n T s =
    count w b n T s + tally newCount w b d n T s := by
  have h (l : Nat) (h : s+l ≤ T) :
      count w b n T (s+l) +
        total (fun t => unused (frame w b n T t) (frame w b n T (t+1))
          (d t) n (n+(T-(t+1)))) s l =
      count w b n T s +
        total (fun t => newCount (frame w b n T t) (frame w b n T (t+1))
          (d t) n (n+(T-(t+1)))) s l := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have z := ih (by omega)
      have a := signed (frame w b n T (s+l)) (frame w b n T (s+l+1)) (d (s+l))
        (show n ≤ n+(T-(s+l+1)) by omega)
      rw [show n+(T-(s+l+1))+1=n+(T-(s+l)) by omega] at a
      rw [total,total,←Nat.add_assoc s l 1]
      unfold count at z ⊢
      omega
  have v := h (T-s) (by omega)
  rwa [Nat.add_sub_of_le lo,final] at v

theorem upper (ok : sound w b d n T s) :
    tally newCount w b d n T s ≤ tally price w b d n T s := by
  apply total_pt
  intro t lo hi
  exact budget (ok t lo (by omega)) _

theorem signed_variation (ok : sound w b d n T s) (lo : s ≤ T) :
    changes (w T) 0 n + bit (w T 0) + 2 * tally unused w b d n T s ≤
    2 * (count w b n T s + tally price w b d n T s) + bit (w T n) := by
  have a := exact_count w b d n lo
  have y := upper ok
  rw [drop_formula,Nat.zero_add]
  omega

#print axioms exact_count
#print axioms signed_variation
end
end BCert.RightFlow
