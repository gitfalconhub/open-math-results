import PackStencil
import Windows

/-! Start tests and a unary count. A start contributes only if
the old word misses the entire start and its adjacent sites.
If the fill continues one step, we also test the next site. -/
namespace BCert.Counterflow
open Classical BCert.Window
noncomputable section

def paid (w : Surface) (r : Nat) : Prop :=
  ¬w.D 1 0 (20+2*r) ∧ w.D 1 0 (22+2*r) ∧
  ¬w.E 0 1 (22+2*r) ∧ ¬w.E 0 1 (24+2*r) ∧ ¬w.E 0 1 (26+2*r) ∧
  (w.D 1 0 (24+2*r) → ¬w.E 0 1 (28+2*r))

def pulse (w : Surface) (r : Nat) := if paid w r then 1 else 0

def enough (w : Surface) (r k : Nat) := k ≤ total (pulse w) 0 (r+1)

def hit (w : Surface) (r k : Nat) : Prop :=
  match k with
  | 0 => paid w r → w.D 1 0 (20+2*r) → False
  | 1 => paid w r → ¬w.D 1 0 (22+2*r) → False
  | 2 => paid w r → w.E 0 1 (22+2*r) → False
  | 3 => paid w r → w.E 0 1 (24+2*r) → False
  | 4 => paid w r → w.E 0 1 (26+2*r) → False
  | _ => paid w r → w.E 0 1 (28+2*r) → w.D 1 0 (24+2*r) → False

theorem hit_rule (w : Surface) (r k : Nat) : hit w r k := by
  unfold hit
  split
  · exact fun h => h.1
  · exact fun h n => n h.2.1
  · exact fun h => h.2.2.1
  · exact fun h => h.2.2.2.1
  · exact fun h => h.2.2.2.2.1
  exact fun h e d => h.2.2.2.2.2 d e

theorem ceiling (w : Surface) (r : Nat) : total (pulse w) 0 r ≤ r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [total]
    have p : pulse w (0+r) ≤ 1 := by unfold pulse;split <;> omega
    omega

theorem first (w : Surface) (r k : Nat) (h : decide (r < k) = true) :
    enough w r k → ¬paid w r → False := by
  replace h := of_decide_eq_true h
  unfold enough
  rw [total,Nat.zero_add]
  have q := ceiling w r
  intro n d
  rw [pulse,if_neg d] at n
  omega

theorem lower (w : Surface) (r k : Nat) (h : decide (r < k ∧ 0 < r) = true) :
    enough w r k → ¬enough w (r-1) (k-1) → False := by
  replace h := of_decide_eq_true h
  unfold enough
  rw [total,Nat.sub_add_cancel h.2]
  have q : pulse w (0+r) ≤ 1 := by unfold pulse;split <;> omega
  omega

theorem other (w : Surface) (r k : Nat) (h : decide (0 < r) = true) :
    enough w r k → ¬paid w r → ¬enough w (r-1) k → False := by
  replace h := of_decide_eq_true h
  unfold enough
  rw [total,Nat.zero_add,Nat.sub_add_cancel h]
  intro n d
  rw [pulse,if_neg d] at n
  omega

theorem step (w : Surface) (r k : Nat) (h : decide (0 < r) = true) :
    enough w r k → ¬enough w (r-1) (k-1) → ¬enough w (r-1) k → False := by
  replace h := of_decide_eq_true h
  unfold enough
  rw [total,Nat.sub_add_cancel h]
  have q : pulse w (0+r) ≤ 1 := by unfold pulse;split <;> omega
  omega

end
end BCert.Counterflow
open BCert.Counterflow
#print axioms hit_rule
#print axioms first
#print axioms lower
#print axioms other
#print axioms step
