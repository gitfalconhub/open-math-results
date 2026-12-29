import GapCompare

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

variable {f : Word} {x k : Nat}

theorem edge_pair (clear : ∀ t : Nat, ¬ f (x+2*t)) (a : Nat) :
    delta (sample f (x+1)) a =
      bit (gap f (x+2*a)) + bit (gap f (x+2*a+1)) := by
  have e := clear a
  have g := clear (a+1)
  have j := clear (a+2)
  rw [show x+2*(a+1)=x+2*a+2 by omega] at g
  rw [show x+2*(a+2)=x+2*a+4 by omega] at j
  rw [delta,sample,sample,show x+1+2*a=x+2*a+1 by omega,
    show x+1+2*(a+1)=x+2*a+3 by omega]
  by_cases u : f (x+2*a+1) <;> by_cases v : f (x+2*a+3) <;>
    simp only [bit,gap_iff,u,v,e,g,j] <;> decide

theorem complete (clear : ∀ t : Nat, ¬ f (x+2*t)) (k : Nat) :
    changes (sample f (x+1)) 0 k =
      total (fun u => bit (gap f u)) x (2*k) := by
  unfold changes
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total,Nat.zero_add,edge_pair clear,ih,
      show 2*(k+1)=2*k+1+1 by omega,total,total,
      show x+(2*k+1)=x+2*k+1 by omega]
    omega

theorem all_edges (clear : ∀ t : Nat, ¬ f (x+2*t)) (hk : 1 ≤ k) :
    changes (sample f (x+1)) 0 k = across f (2*k) x := by
  have e := clear k
  have g := clear (k+1)
  rw [show x+2*(k+1)=x+2*k-1+3 by omega] at g
  have a : ¬left f (x+2*k) := fun l => e l.1
  have b : ¬right f (x+2*k-1) := fun r => g r.2.2.2
  have d : bit (gap f (x+2*k-1)) = bit (left f (x+2*k-1)) := by
    simp [gap,b]
  rw [complete clear,across]
  have s := total.eq_2 (fun u => bit (gap f u)) x (2*k-1)
  rw [show (2*k-1).succ=2*k by omega,show x+(2*k-1)=x+2*k-1 by omega,d] at s
  simp only [s,show bit (left f (x+2*k))=0 by simp [bit,a],Nat.add_zero]

#print axioms edge_pair
#print axioms all_edges
end
end BCert.GapCut
