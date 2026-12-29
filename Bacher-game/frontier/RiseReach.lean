import RiseRoute
import RiseScreen

namespace BCert.RiseTransfer
open Window Window.Runs Second Classical
noncomputable section

/-! Follow possible sources using only the preceding row from
the chosen cut onward. A vertex is marked at most once even when
several routes lead to it. -/

inductive reached (p : Field) (r x : Nat) (seed : Word) : Nat → Prop
  | base {t} (lo : x≤t) (hi : t<x+r+1) (init : seed t)
      (ok : feasible p r t) : reached p r x seed t
  | fresh {t} (hi : x+r+1≤t) (ok : feasible p r t)
      (cost : test p r t) : reached p r x seed t
  | follow {u t} (hi : x+r+1≤t) (ok : feasible p r t)
      (prev : reached p r x seed u) (dir : dest p r u=t) :
      reached p r x seed t

variable {p : Field} {r x t : Nat} {seed : Word}

def starts (p : Field) (r x : Nat) (seed : Word) :=
  ∀ t, x≤t → t<x+r+1 → arrives p r t → seed t

theorem parent (hr : 3≤r) (ht : x+r+1≤t) (z : leaves p r t) :
    ∃ u, x≤u ∧ u<t ∧ arc p r u t ∧ arrives p r u := by
  rcases z with a|a|a
  · exact ⟨t-r-1,by omega,by omega,.inl ⟨a,by omega⟩,.inl a⟩
  · exact ⟨t-r+1,by omega,by omega,.inr (.inl ⟨a,by omega⟩),.inr (.inl a)⟩
  exact ⟨t-2,by omega,by omega,.inr (.inr ⟨a,by omega⟩),.inr (.inr a)⟩

theorem marked (l : Laws p) (hr : 3≤r) (hx : r+5≤x)
    (s : starts p r x seed) (h : x≤t) (m : arrives p r t) :
    reached p r x seed t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    have k := active l hr m
    by_cases q : t<x+r+1
    · exact .base h q (s _ h q m) k
    by_cases z : leaves p r t
    · obtain ⟨u,a,b,c,d⟩ := parent hr (by omega : x+r+1≤t) z
      exact .follow (by omega) k (ih _ b a d) (direction l hr (by omega) c)
    exact .fresh (by omega) k (screen l hr (by omega) ⟨m,z⟩)

theorem previous_only (l : Laws p) (hr : 3≤r) (hx : r+5≤x)
    (h : x≤t) (m : arrives p r t) :
    reached p r x (fun _ => True) t :=
  marked l hr hx (fun _ _ _ _ => trivial) h m

#print axioms parent
#print axioms marked
#print axioms previous_only
end
end BCert.RiseTransfer
