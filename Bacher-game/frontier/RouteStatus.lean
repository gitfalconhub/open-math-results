import RouteStop

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

variable {p : Field} {r t x : Nat}

/-- Every loss of a path has a certificate on the preceding row. -/
theorem stopped (l : Laws p) (hr : 3≤r) (ht : 2*r+6≤t)
    (i : leaves p r t) (z : ¬arrives p r t) : stopTest p r t := by
  by_cases m : long p r (t-r+1)
  · exact stop_long l hr ht m z
  obtain ⟨b,u,v⟩ := missing_left l hr ht
    (show short p r (t-r-1) ∨ carry p r (t-2) from
      i.imp_right (fun a => a.resolve_left m))
  unfold old at u
  have left : ¬p.E r (t-1) := by
    intro a
    have q := ((l.e (by omega) (by omega)).mp a).2.2.1
    rw [show t-1-r=t-r-1 by omega] at q
    exact q u
  have up : ¬p.E r (t-r) :=
    fun a => ((l.e (by omega) (by omega)).mp a).2.1 u
  refine .inr ⟨b,may l hr (by omega) u,?_⟩
  by_cases f : front p r t
  · rw [if_pos f]
    apply v
    intro e
    apply z
    right; left
    rw [long,fall,show t-1-2=t-3 by omega]
    exact ⟨f,e,left⟩
  rw [if_neg f]
  by_cases c : p.E (r-1) t
  · exact .inl c
  right
  by_cases d : p.E r (t-2)
  · have j := (l.e (by omega) (by omega)).mp d
    rw [show t-2-1=t-3 by omega] at j
    exact .inr ⟨j.1,v j.2.1⟩
  exact .inl (shows_gate l hr (by omega) (byContradiction fun h =>
    z (.inl ⟨f,d,(l.e (by omega) (by omega)).mpr ⟨c,left,up,h⟩⟩)))

/-- Off the exceptional sets the outgoing signal is just the
incoming signal. Only one of the two tests matters at any one site. -/
theorem transparent (l : Laws p) (hr : 3≤r) (ht : 2*r+6≤t)
    (n : if leaves p r t then ¬stopTest p r t else ¬test p r t) :
    arrives p r t ↔ leaves p r t := by
  by_cases i : leaves p r t
  · rw [if_pos i] at n
    exact ⟨fun _ => i,fun _ => byContradiction fun a => n (stopped l hr ht i a)⟩
  rw [if_neg i] at n
  exact ⟨fun a => False.elim (n (screen l hr ht ⟨a,i⟩)),fun b => False.elim (i b)⟩

#print axioms stopped
#print axioms transparent
end
end BCert.RiseTransfer
