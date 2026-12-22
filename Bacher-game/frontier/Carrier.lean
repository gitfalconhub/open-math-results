import OddToggle

/-! Exact two-step recurrence and an upper bound by one-particle paths.
The argument is for the original three-heap game and does not require
any eventual periodicity. The one-step inputs are EvenRay.options and
OddRow.excludeA / excludeD. -/

namespace BCert.Fronts
open EvenRay (triple options)
open OddRow (excludeA excludeD)
variable {L : Set Pos} {a b n : ℕ}

/-- A gap is a pair of missing predecessor hits spaced b-a apart. -/
def Gap (L : Set Pos) (a b n : ℕ) : Prop :=
  ¬triple L a b (n-a) ∧ ¬triple L a b (n-b)

/-- A carrier retains a gap even if the position itself is masked.
Below the recurrence threshold it records just the actual game. -/
def Carrier (L : Set Pos) (a b n : ℕ) : Prop :=
  triple L a b n ∨ (b<n ∧ Gap L a b n)

theorem carrier_iff (law : IsPSet L) (pa : 0<a) (lt : a<b) (hi : b<n) :
    Carrier L a b n ↔ Gap L a b n :=
  ⟨fun h => h.elim (fun v => ((options law pa lt hi).mp v).2) And.right,
    fun g => .inr ⟨hi,g⟩⟩

private theorem gap_expand (law : IsPSet L) (pa : 0<a) (lt : a<b) (hn : 2*b<n) :
    Gap L a b n ↔
      triple L a b (n-(a+b)) ∨
      (triple L a (b-a) (n-a) ∧ triple L a b (n-2*b)) ∨
      (triple L a (b-a) (n-b) ∧ triple L a b (n-2*a)) ∨
      (triple L a b (n-2*a) ∧ triple L a b (n-2*b)) := by
  have ban (h : triple L a (b-a) (n-b)) : ¬triple L a (b-a) (n-a) := by
    rw [show n-a=n-b+(b-a) by omega]
    exact excludeD law (by omega) (by omega) h
  unfold Gap
  rw [options law pa lt (by omega : b<n-a), options law pa lt (by omega : b<n-b),
    show n-a-a=n-2*a by omega,show n-b-b=n-2*b by omega,
    show n-a-b=n-(a+b) by omega,show n-b-a=n-(a+b) by omega]
  constructor
  · rintro ⟨A,B⟩
    by_cases p : triple L a b (n-(a+b))
    · exact .inl p
    by_cases x : triple L a (b-a) (n-a)
    · exact .inr (.inl ⟨x,Classical.byContradiction
        (fun ny => B ⟨fun z => ban z x,p,ny⟩)⟩)
    have y := Classical.byContradiction (fun z => A ⟨x,z,p⟩)
    by_cases w : triple L a (b-a) (n-b)
    · exact .inr (.inr (.inl ⟨w,y⟩))
    exact .inr (.inr (.inr ⟨y,Classical.byContradiction (fun z => B ⟨w,p,z⟩)⟩))
  rintro (p|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩)
  · exact ⟨fun f => f.2.2 p,fun f => f.2.1 p⟩
  · exact ⟨fun f => f.1 x,fun f => f.2.2 y⟩
  · exact ⟨fun f => f.2.1 y,fun f => f.1 x⟩
  exact ⟨fun f => f.2.1 x,fun f => f.2.2 y⟩

private theorem repair (law : IsPSet L) (pa : 0<a) (lt : a<b) (hn : 2*b+a<n)
    (x : triple L a b (n-2*a)) (y : triple L a b (n-2*b)) :
    Gap L a b (n-(a+b)) := by
  constructor
  · intro u
    have m := excludeD law (show 0<b by omega) (by omega) u
    rw [show n-(a+b)-a+b=n-2*a by omega] at m
    exact m x
  intro u
  have m := excludeA law pa (by omega) u
  rw [show n-(a+b)-b+a=n-2*b by omega] at m
  exact m y

/-- The only nonlinear contribution not already explained by the
previous central hit is the repair of a masked gap. -/
theorem two_step (law : IsPSet L) (pa : 0<a) (lt : a<b) (hn : 2*b+a<n) :
    triple L a b n ↔ ¬triple L a (b-a) n ∧
      (triple L a b (n-(a+b)) ∨
       (triple L a (b-a) (n-a) ∧ triple L a b (n-2*b)) ∨
       (triple L a (b-a) (n-b) ∧ triple L a b (n-2*a)) ∨
       (triple L a (b-a) (n-(a+b)) ∧ triple L a b (n-2*a) ∧ triple L a b (n-2*b))) := by
  rw [options law pa lt (show b<n by omega)]
  change (¬triple L a (b-a) n ∧ Gap L a b n) ↔ _
  rw [gap_expand law pa lt (by omega : 2*b<n)]
  apply and_congr_right'
  constructor
  · rintro (h|h|h|⟨x,y⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    by_cases w : triple L a (b-a) (n-(a+b))
    · exact .inr (.inr (.inr ⟨w,x,y⟩))
    exact .inl ((options law pa lt (by omega)).mpr ⟨w,repair law pa lt hn x y⟩)
  rintro (h|h|h|⟨_,x,y⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  exact .inr (.inr (.inr ⟨x,y⟩))

/-- Necessary transport rule. A carrier at n comes from a carrier
at n-(a+b) or an actual hit on one side with an opposing mask. -/
theorem carrier_step (law : IsPSet L) (pa : 0<a) (lt : a<b) (hn : 2*b+a<n)
    (h : Carrier L a b n) :
    Carrier L a b (n-(a+b)) ∨
    (triple L a (b-a) (n-a) ∧ triple L a b (n-2*b)) ∨
    (triple L a (b-a) (n-b) ∧ triple L a b (n-2*a)) := by
  have g := (carrier_iff law pa lt (by omega : b<n)).mp h
  rcases (gap_expand law pa lt (by omega : 2*b<n)).mp g with h|h|h|⟨x,y⟩
  · exact .inl (.inl h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  exact .inl (.inr ⟨by omega,repair law pa lt hn x y⟩)

#print axioms two_step
#print axioms carrier_step
end BCert.Fronts
