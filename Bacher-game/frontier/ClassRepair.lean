import ClassMaster
import Windows

namespace BCert.Cylinder
open Finset Classical
noncomputable section

/-! Two endpoint errors can account for a changed sampled edge.
The surviving changes have disjoint physical intervals of length b. -/
open Window

def cost (e : Word) (j : ℕ) := if e j then 1 else 0

variable {f g e : Word} {a n b m : ℕ}

theorem counted (e : Word) (m : ℕ) : total (cost e) 0 m = number e m := by
  unfold number
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total,Nat.zero_add,ih,sum_range_succ]; rfl

theorem charge_le (e : Word) (fit : a+n≤m) : total (cost e) a n ≤ number e m := by
  have h := Window.mono (c:=cost e) (a:=0) fit
  rw [counted e m,splitCost (by omega : a≤a+n),Nat.zero_add,Nat.add_sub_cancel_left] at h
  omega

theorem edge_repair (ok : ∀ j, ¬e j → (g j ↔ f (b*j))) (j : ℕ) :
    delta g j ≤ changes f (b*j) b + cost e j + cost e (j+1) := by
  by_cases z : changes f (b*j) b = 0
  · have eq := Window.constant (v:=f) (a:=b*j) (Nat.zero_le b)
      (by simpa [changes,total] using z)
    rw [Nat.add_zero,←Nat.mul_succ] at eq
    by_cases c : e j
    · simp [cost,c,delta]; split <;> omega
    by_cases d : e (j+1)
    · simp [cost,d,delta]; split <;> omega
    have v := (ok _ c).trans (eq.trans (ok _ d).symm)
    simp [delta,v]
  unfold delta; split <;> omega

theorem repair (ok : ∀ j, ¬e j → (g j ↔ f (b*j))) (fit : a+n<m) :
    changes g a n ≤ changes f (b*a) (b*n) + 2*number e m := by
  have c : ∀ j, changes g a j ≤ changes f (b*a) (b*j) +
        total (cost e) a j + total (cost e) (a+1) j := by
    intro j
    induction j with
    | zero => simp [changes,total]
    | succ j ih =>
      have u := edge_repair ok (a+j)
      unfold changes at *
      rw [total,Nat.mul_succ,splitCost (Nat.le_add_right (b*j) b),
        Nat.add_sub_cancel_left,←Nat.mul_add,total.eq_2 (cost e),total.eq_2 (cost e),
        show a+1+j=a+j+1 by omega]
      omega
  have x := charge_le (a:=a) (m:=m) (n:=n) e (by omega)
  have y := charge_le (a:=a+1) (m:=m) (n:=n) e (by omega)
  have v := c n
  omega

#print axioms counted
#print axioms charge_le
#print axioms edge_repair
#print axioms repair
end
end BCert.Cylinder
