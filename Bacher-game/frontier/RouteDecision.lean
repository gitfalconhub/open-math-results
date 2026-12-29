import RouteFacts

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

namespace Track

/-! Deciding the one permitted outgoing type from partial evidence. -/
def on (p : Field) (r : Nat) (q : Evidence) (t : Nat) : Prop :=
  if front p r t then q.yes (t-3) ∧ q.no (t-1)
  else if p.E (r-1) t then q.yes (t-r-1) ∧ q.yes (t-r+1)
  else q.no (t-2) ∧ q.yes t

def off (p : Field) (r : Nat) (q : Evidence) (t : Nat) : Prop :=
  if front p r t then q.no (t-3) ∨ q.yes (t-1)
  else if p.E (r-1) t then q.no (t-r-1) ∨ q.no (t-r+1) ∨ ¬two p r (t-r-1)
  else q.yes (t-2) ∨ q.no t

variable {p : Field} {r t : Nat} {q : Evidence}

theorem pass (hr : 3≤r) (ht : 2*r+6≤t) (v : Valid p r q)
    (h : on p r q t) : arrives p r t := by
  unfold on at h
  split at h
  · rename_i m
    right; left
    rw [long,fall,show t-1-2=t-3 by omega]
    exact ⟨m,v.y h.1,v.n h.2⟩
  rename_i m
  split at h
  · rename_i b
    right; right
    rw [carry,old,old,show t+2-r-1=t-r+1 by omega]
    exact ⟨m,b,v.y h.1,v.y h.2⟩
  exact .inl ⟨m,v.n h.1,v.y h.2⟩

theorem fail_at (l : Laws p) (hr : 3≤r) (ht : 2*r+6≤t) (v : Valid p r q)
    (h : off p r q t) : ¬arrives p r t := by
  unfold off at h
  rintro (k|m|c)
  · have b := ((l.e (by omega) (by omega)).mp k.2.2).1
    rw [if_neg k.1,if_neg b] at h
    exact h.elim (fun e => k.2.1 (v.y e)) (fun e => v.n e k.2.2)
  · rw [if_pos m.1] at h
    have u := m.2.1
    rw [show t-1-2=t-3 by omega] at u
    exact h.elim (fun e => v.n e u) (fun e => m.2.2 (v.y e))
  rw [if_neg c.1,if_pos c.2.1] at h
  have a := c.2.2.2
  rw [old,show t+2-r-1=t-r+1 by omega] at a
  rcases h with e|e|e
  · exact v.n e c.2.2.1
  · exact v.n e a
  apply e
  refine double l hr (by omega) c.2.2.1 ?_
  rw [show t-r-1+2=t-r+1 by omega]
  exact a

#print axioms pass
#print axioms fail_at
end Track
end
end BCert.RiseTransfer
