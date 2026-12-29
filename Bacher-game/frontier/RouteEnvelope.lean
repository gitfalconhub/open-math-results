import RouteDecision

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

/-! A pair of bit sets bracket every actual outgoing edge.
The checks below are local and go only forward. In the initial band
only edges crossing the cut are required. -/

def fromMask (p : Field) (r x : Nat) (w : Word) (t : Nat) : Prop :=
  ∃ u, x≤u ∧ u<t ∧ w u ∧ dest p r u=t

def coversAt (p : Field) (r : Nat) (lo hi : Word) (t : Nat) :=
  (lo t → arrives p r t) ∧ (arrives p r t → hi t)

structure Bounds (p : Field) (r x R : Nat) (q : Evidence) (lo hi : Word) : Prop where
  start : ∀ t, x≤t → t<x+r+1 → t<R → x+r+1≤dest p r t → coversAt p r lo hi t
  lower : ∀ t, x+r+1≤t → t<R → lo t →
    on p r q t ∨ (fromMask p r x lo t ∧ ¬stopTest p r t)
  upper : ∀ t, x+r+1≤t → t<R → ¬hi t →
    off p r q t ∨ (¬fromMask p r x hi t ∧ ¬test p r t)

variable {p : Field} {r x R t u : Nat} {lo hi : Word} {q : Evidence}

theorem sent (l : Laws p) (hr : 3≤r) (hu : r<u)
    (a : arrives p r u) (d : dest p r u=t) : leaves p r t := by
  rcases a with k|m|c
  · have b := ((l.e (by omega) hu).mp k.2.2).1
    rw [dest,if_neg k.1,if_neg b] at d
    left
    rw [show t-r-1=u by omega]
    exact k
  · rw [dest,if_pos m.1] at d
    right; left
    rw [show t-r+1=u by omega]
    exact m
  rw [dest,if_neg c.1,if_pos c.2.1] at d
  right; right
  rw [show t-2=u by omega]
  exact c

theorem envelope (l : Laws p) (hr : 3≤r) (hx : r+5≤x)
    (v : Valid p r q) (b : Bounds p r x R q lo hi)
    (a : x≤t) (c : t<R) (d : x+r+1≤dest p r t) : coversAt p r lo hi t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t<x+r+1
    · exact b.start t a h c d
    have k : x+r+1≤t := by omega
    constructor
    · intro y
      rcases b.lower _ k c y with e|⟨⟨u,i,j,z,m⟩,g⟩
      · exact pass hr (by omega) v e
      have s := (ih u j i (by omega) (by omega)).1 z
      have f := sent l hr (by omega) s m
      exact byContradiction fun n => g (stopped l hr (by omega) f n)
    intro y
    apply byContradiction
    intro z
    rcases b.upper _ k c z with e|⟨f,g⟩
    · exact fail_at l hr (by omega) v e y
    have i : leaves p r t := byContradiction fun m => g (screen l hr (by omega) ⟨y,m⟩)
    obtain ⟨u,i,j,e,s⟩ := parent hr k i
    have a := direction l hr (by omega) e
    exact f ⟨u,i,j,(ih _ j i (by omega) (by omega)).2 s,a⟩

#print axioms sent
#print axioms envelope
end Track
end
end BCert.RiseTransfer
