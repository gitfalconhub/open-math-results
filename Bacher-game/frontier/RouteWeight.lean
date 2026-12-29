import RouteStatus

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Select any collection of final destinations. The selection travels
backwards along the hypothetical destinations, whether the edges are
present or absent. No answers of row r are used to decide the weight. -/
namespace Track

def follow (p : Field) (r R n t : Nat) : Prop :=
  if _h : t<R ∧ t<dest p r t then follow p r R n (dest p r t)
  else R≤t ∧ t<R+2*n
termination_by R-t
decreasing_by omega

def tracks (p : Field) (r x X : Nat) (w : Word) :=
  ∀ t, x+r+1≤t → t<X+r+1 → (w (dest p r t) ↔ w t)

def weight (p : Field) (r x : Nat) (w : Word) :=
  total (fun t => bit (w (t+r+1)) * bit (short p r t)) x (r+1) +
  total (fun t => bit (w (t+r-1)) * bit (long p r t)) (x+2) (r-1) +
  total (fun t => bit (w (t+2)) * bit (carry p r t)) (x+r-1) 2

def price (f : Word) (r x m : Nat) (w : Word) :=
  total (fun z => bit (w (z+r+1)) * bit (f (z+r+1))) x m

def stoppedAt (p : Field) (r t : Nat) := leaves p r t ∧ ¬arrives p r t

variable {p : Field} {r x X t : Nat} {w : Word}

theorem keyed (p : Field) (hr : 3≤r) (x X n : Nat) :
    tracks p r x X (follow p r (X+r+1) n) := by
  intro t _ b
  have y : t<dest p r t := by
    unfold dest
    split
    · omega
    split <;> omega
  conv => rhs; rw [follow, dif_pos ⟨b,y⟩]

theorem target {R n : Nat} (p : Field) (r : Nat) (e : R≤t) :
    follow p r R n t ↔ t<R+2*n := by
  rw [follow, dif_neg (fun z => (by omega : ¬t<R) z.1)]
  simp [e]

theorem step_cost (l : Laws p) (hr : 3≤r) (ht : 2*r+4≤t)
    (tr : w (dest p r t) ↔ w t) :
    bit (w (t+r+1)) * bit (short p r t) +
      bit (w (t+r-1)) * bit (long p r t) +
      bit (w (t+2)) * bit (carry p r t) +
      bit (w t) * bit (stoppedAt p r t) =
    bit (w t) * bit (short p r (t-r-1)) +
      bit (w t) * bit (long p r (t-r+1)) +
      bit (w t) * bit (carry p r (t-2)) +
      bit (w t) * bit (birth p r t) := by
  have a : ∀ (f : Prop) (u : Nat), (f → arc p r t u) →
      bit (w u) * bit f = bit (w t) * bit f := by
    intro f u h
    by_cases v : f
    · rw [←direction l hr (by omega) (h v),propext tr]
    simp [bit,v]
  rw [a _ _ (fun h => .inl ⟨h,rfl⟩),a (long p r t) _ (fun h => .inr (.inl ⟨h,rfl⟩)),
      a (carry p r t) _ (fun h => .inr (.inr ⟨h,rfl⟩))]
  have b := congrArg (fun v => bit (w t) * v) (balance p r t)
  rw [single l hr ht,terminal_loss l hr ht,spent] at b
  simpa only [Nat.left_distrib,stoppedAt] using b

#print axioms keyed
#print axioms target
#print axioms step_cost
end Track
end
end BCert.RiseTransfer
