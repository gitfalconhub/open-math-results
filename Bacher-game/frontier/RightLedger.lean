import DropTrace

/-! Count an ordinary drop and a supporting rise at the same edge
once. A single pending bit lets the old edges move one site to
the left without counting an old occurrence twice. -/
namespace BCert.RightFlow
open Window Window.Directed Window.Runs
open Classical
noncomputable section

structure Frame where
  q : Word
  aux : Word

structure Gate where
  safe : Word
  fee : Word

def mark (f : Frame) (n e : Nat) :=
  (e<n ∧ dropAt f.q e) ∨ f.aux e

def carry (o f : Frame) (d : Gate) (n e : Nat) :=
  e<n ∧ f.q e ∧ ¬ o.q (e+1) ∧ d.safe e

def signal (o f : Frame) (d : Gate) (n e : Nat) :=
  (e<n ∧ d.fee e) ∨ (f.aux e ∧ ¬ o.aux (e+1))

structure Valid (o f : Frame) (d : Gate) (n : Nat) : Prop where
  apart : ∀ e, f.aux e → ¬ f.q (e+1)
  regular : ∀ e, e < n → dropAt f.q e → ¬ f.aux e → ¬ d.fee e →
    ¬ o.q (e+1) ∧ d.safe e
  back : ∀ e, e+1 < n → d.safe (e+1) → ¬ d.fee e → d.safe e
  fresh : ∀ e, e+1 < n → ¬ f.q e → f.q (e+1) → ¬ o.q (e+1) →
    d.safe (e+1) → d.fee e

variable {o f : Frame} {d : Gate} {n e : Nat}

theorem support (p : Valid o f d n)
    (live : mark f n e ∨ carry o f d n (e+1))
    (noOld : ¬ mark o n (e+1)) (noCarry : ¬ carry o f d n e) :
    signal o f d n e := by
  rcases live with h | ⟨lt,q,empty,d1⟩
  · by_cases aux : f.aux e
    · exact .inr ⟨aux,fun h => noOld (.inr h)⟩
    obtain ⟨lt,drop⟩ := h.resolve_right aux
    refine .inl ⟨lt,byContradiction fun v => ?_⟩
    have g := p.regular e lt drop aux v
    exact noCarry ⟨lt,drop.1,g⟩
  have off : ¬ o.q (e+1) := fun v => noOld (.inl ⟨lt,v,empty⟩)
  refine .inl ⟨by omega,byContradiction fun no => ?_⟩
  have zero : ¬ f.q e := fun v => noCarry ⟨by omega,v,off,p.back e lt d1 no⟩
  exact no (p.fresh e lt zero q off d1)

theorem excl (p : Valid o f d n) (edge : mark f n e) :
    ¬ carry o f d n (e+1) := by
  intro v
  rcases edge with h|h
  · exact h.2.2 v.2.1
  exact p.apart e h v.2.1

def demand (o f : Frame) (d : Gate) (n e : Nat) :=
  bit (mark f n e) + bit (carry o f d n (e+1))
def supply (o f : Frame) (d : Gate) (n e : Nat) :=
  bit (mark o n (e+1)) + bit (carry o f d n e)

theorem one (p : Valid o f d n) (e : Nat) :
    demand o f d n e ≤ 1 := by
  by_cases h : mark f n e
  · simp [demand,bit,h,excl p h]
  simp only [demand,bit,if_neg h,Nat.zero_add]
  split <;> decide

theorem cost (p : Valid o f d n) (e : Nat) :
    demand o f d n e ≤ supply o f d n e + bit (signal o f d n e) := by
  have u := one p e
  by_cases h : mark o n (e+1)
  · rw [supply,show bit (mark o n (e+1))=1 by simp [bit,h]]
    omega
  by_cases v : carry o f d n e
  · rw [supply,show bit (carry o f d n e)=1 by simp [bit,v]]
    omega
  by_cases live : mark f n e ∨ carry o f d n (e+1)
  · rw [show bit (signal o f d n e)=1 by simp [bit,support p live h v]]
    omega
  have a := mt Or.inl live
  have b := mt Or.inr live
  simp [demand,bit,a,b]

#print axioms support
#print axioms cost
end
end BCert.RightFlow
