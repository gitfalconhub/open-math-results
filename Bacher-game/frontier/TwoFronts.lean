import Carrier
import OddThree

/-! Directional transport of gaps for odd heaps. Steps 2a and 2b sum
to two waits of length a+b. Any turn can therefore be removed without
changing the times of later steps. Failure of both directional routes
at one even target gives an actual high odd P position. -/

namespace BCert.Fronts
open EvenRay (triple)
open OddRow (Seed FromOdd)
variable {L : Set Pos} {a b x y n s k l J : ℕ} {P Q : ℕ → Prop}

/-- A path with waiting steps of length s and one other step length k.
The latter is permitted at a destination only when P holds there. -/
inductive Run (s k : ℕ) (P : ℕ → Prop) (x : ℕ) : ℕ → Prop
  | here : Run s k P x x
  | wait {y : ℕ} : Run s k P x y → Run s k P x (y+s)
  | step {y : ℕ} : Run s k P x y → P (y+k) → Run s k P x (y+k)

private theorem turn (sum : k+l=s+s) (r : Run s k P x y) :
    Run s l Q x y ∨ Run s k P x (y+l) := by
  induction r with
  | here => exact .inl .here
  | @wait v _ ih =>
    rcases ih with t|t
    · exact .inl t.wait
    right
    rw [show v+s+l=v+l+s by omega]
    exact t.wait
  | @step v path _ _ =>
    right
    rw [show v+k+l=v+s+s by omega]
    exact path.wait.wait

/-- Adding a step of either type preserves the existence of a path
with at most one non-waiting step length. -/
theorem erase_turn (sum : k+l=s+s)
    (r : Run s k P x y ∨ Run s l Q x y) (allow : Q (y+l)) :
    Run s k P x (y+l) ∨ Run s l Q x (y+l) := by
  rcases r with r|r
  · rcases turn (Q:=Q) sum r with t|t
    · exact .inr (t.step allow)
    exact .inl t
  exact .inr (r.step allow)

/-- A path at a specified endpoint, restricted to one of the two
directions after removing waits. -/
def Directional (L : Set Pos) (a b x n : ℕ) : Prop :=
  Run (a+b) (2*a) (fun y => 2*b+a<y ∧ triple L a (b-a) (y-b)) x n ∨
  Run (a+b) (2*b) (fun y => 2*b+a<y ∧ triple L a (b-a) (y-a)) x n

def Reached (L : Set Pos) (a b n : ℕ) : Prop :=
  ∃ x : ℕ, 0<x ∧ x≤2*b+a ∧ Carrier L a b x ∧ Directional L a b x n

/-- For the actual game, every carrier can be traced to the short
initial interval with non-waiting steps in just one direction. -/
theorem trace (law : IsPSet L) (pa : 0<a) (lt : a<b) (pn : 0 < n)
    (hit : Carrier L a b n) : Reached L a b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n≤2*b+a
    · exact ⟨n,pn,low,hit,.inl .here⟩
    have big : 2*b+a<n := by omega
    rcases carrier_step law pa lt big hit with h|⟨m,v⟩|⟨m,v⟩
    · obtain ⟨x,px,bx,hx,r⟩ := ih (n-(a+b)) (by omega) (by omega) h
      refine ⟨x,px,bx,hx,?_⟩
      have w : Directional L a b x (n-(a+b)+(a+b)) :=
        r.elim (fun l => .inl l.wait) (fun l => .inr l.wait)
      rwa [Nat.sub_add_cancel (by omega : a+b≤n)] at w
    · obtain ⟨x,px,bx,hx,r⟩ := ih (n-2*b) (by omega) (by omega) (.inl v)
      refine ⟨x,px,bx,hx,?_⟩
      unfold Directional at r
      have w := erase_turn (show 2*a+2*b=a+b+(a+b) by omega) r (by
        rw [Nat.sub_add_cancel (by omega : 2*b≤n)]
        exact ⟨big,m⟩)
      rwa [Nat.sub_add_cancel (by omega : 2*b≤n)] at w
    · obtain ⟨x,px,bx,hx,r⟩ := ih (n-2*a) (by omega) (by omega) (.inl v)
      refine ⟨x,px,bx,hx,?_⟩
      unfold Directional at r
      have w := erase_turn (show 2*b+2*a=a+b+(a+b) by omega) r.symm (by
        rw [Nat.sub_add_cancel (by omega : 2*a≤n)]
        exact ⟨big,m⟩)
      rw [Nat.sub_add_cancel (by omega : 2*a≤n)] at w
      exact w.symm

/-- If neither front can reach this even target, an odd predecessor
is P. No eventual periodicity is required. -/
theorem seed_of_clear (law : IsPSet L) (oa : a%2=1) (ob : b%2=1) (lt : a<b)
    (large : J+b<n) (en : n%2=0) (clear : ¬Reached L a b n) :
    Seed L a b J := by
  by_contra none
  apply clear
  apply trace law (by omega) lt (by omega)
  exact .inr ⟨by omega,fun h => none ⟨n-a,by omega,by omega,h⟩,
    fun h => none ⟨n-b,by omega,by omega,h⟩⟩

/-- Application to the anchor-three induction. The test uses only
one cleared even endpoint. The existence of such an endpoint for
every b remains open. -/
theorem three_of_clear (law : IsPSet L) (hb : b%6=1) (lo : 7≤b) (bound : b-3≤J)
    (prev : FromOdd L 3 (b-6) J) (large : J-(3+b)+b<n)
    (en : n%2=0) (clear : ¬Reached L 3 b n) :
    ∃ N, FromOdd L 3 b N := by
  apply (OddRow.three law hb lo bound prev).2.1.mpr
  apply (OddRow.seed_window law (by decide : 3%2=1) (by omega : b%2=1) (by omega)).mp
  exact seed_of_clear law (by decide) (by omega) (by omega) large en clear

#print axioms erase_turn
#print axioms trace
#print axioms seed_of_clear
#print axioms three_of_clear
end BCert.Fronts
