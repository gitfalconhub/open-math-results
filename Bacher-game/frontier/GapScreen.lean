import GapCompare

namespace BCert.GapCut
open Window Window.Runs Classical
noncomputable section

/-! A single-row test in which every new term is read off the preceding
row. Consecutive mixed gates require a separate test on the left. -/
def Gates (f h g : ArrayWord) :=
  ∀ r, 2 ≤ r → ∀ u, 2*r < u →
    (h r u ↔ g r u ∧ ¬h r (u-1) ∧ ¬f r u)

def first (f g : ArrayWord) (r u : Nat) :=
  ¬f (r-1) (u+1) ∧ g r (u+2) ∧ (¬g r u ∨ g r (u-1))

def second (f g : ArrayWord) (r u : Nat) :=
  ¬f (r-1) (u+2) ∧ g r (u-1) ∧ ¬g r (u+1)

def event (f g : ArrayWord) (r y : Nat) :=
  gap (f (r-1)) (y+r) ∨ first f g r (y+r) ∨ second f g r (y+r)

variable {f g h : ArrayWord} {r y u : Nat}

theorem from_left (law : Recurs f h) (gates : Gates f h g)
    (hr : 3 ≤ r) (hu : 2*r+1 < u)
    (a : left (f r) (u+1)) (off : ¬h r u) (on : h r (u+2)) :
    first f g r u := by
  have yes := (law r (by omega) _ (by omega)).mp a.1
  have no := (gates r (by omega) _ (by omega)).mp on
  refine ⟨yes.1,no.1,?_⟩
  by_cases b : g r u
  · have old : h r (u-1) := by
      apply byContradiction
      intro v
      exact off ((gates r (by omega) _ (by omega)).mpr ⟨b,v,yes.2.1⟩)
    exact .inr ((gates r (by omega) _ (by omega)).mp old).1
  exact .inl b

theorem from_right (law : Recurs f h) (gates : Gates f h g)
    (hr : 3 ≤ r) (hu : 2*r+1 < u)
    (a : right (f r) (u-1)) (on : h r (u-1)) (off : ¬h r (u+1)) :
    second f g r u := by
  have yes := a.2.2.2
  have skip := a.2.2.1
  rw [show u-1+3 = u+2 by omega] at yes
  rw [show u-1+2 = u+1 by omega] at skip
  have k := (law r (by omega) _ (by omega)).mp yes
  have e := (gates r (by omega) _ (by omega)).mp on
  refine ⟨k.1,e.1,fun v => ?_⟩
  apply off
  apply (gates r (by omega) _ (by omega)).mpr
  exact ⟨v,fun z => ((gates r (by omega) u (by omega)).mp z).2.1 on,skip⟩

theorem screen (law : Recurs f h) (gates : Gates f h g)
    (hr : 3 ≤ r) (hy : 2*r < y)
    (w : need (f r) r y) (absent : ¬gap (f r) y) :
    event f g r y := by
  rcases w with a|a
  · rcases on_right law hr hy a with bad|north|paid
    · exact False.elim (absent bad)
    · exact .inl north
    exact .inr (.inr (from_right law gates hr (by omega) a paid.1 paid.2))
  rcases on_left law hr hy a with bad|north|paid
  · exact False.elim (absent bad)
  · exact .inl north
  exact .inr (.inl (from_left law gates hr (by omega) a paid.1 paid.2))

theorem simple (law : Recurs f h) (gates : Gates f h g)
    (hr : 3 ≤ r) (hy : 2*r < y) (w : Nat) :
    across (f r) r (y+w) ≤ across (f r) r y +
      total (fun j => bit (event f g r j)) y w := by
  induction w with
  | zero => simp [total]
  | succ w ih =>
    rw [←Nat.add_assoc,total]
    have d := slide (f r) (y+w) (show 1 ≤ r by omega)
    have fee : bit (need (f r) r (y+w)) ≤
        bit (gap (f r) (y+w)) + bit (event f g r (y+w)) := by
      by_cases ok : need (f r) r (y+w)
      · by_cases now : gap (f r) (y+w)
        · simp [bit,ok,now]
        simp [bit,ok,now,screen law gates hr (by omega) ok now]
      simp [bit,ok]
    omega

#print axioms screen
#print axioms simple
end
end BCert.GapCut
