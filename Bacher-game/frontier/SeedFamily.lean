import SeedBridge
import TailFour
import ChainUpper

/-!
Two fixed scales control arbitrarily large fourth piles.
The hypotheses are sufficient. No converse for those hypotheses is asserted.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {a x w n d c h i : ℕ}

private theorem fourthHit (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (ow : w%2=1) (lo : 2*n*(4*x)+4*x < w) (hi : w < 2*n*(4*x)+8*x)
    (gate : Q L x (3*x-1) w) (back : ¬ Q L x (4*x) (w-1))
    (prev : ¬ Q L x (4*x) (w-x)) : Q L x (4*x) w := by
  have prior : Q L (x-1) (4*x) (w-4*x) :=
    evenBand (j:=2*n) law (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  apply ordered law (by omega) (by omega) (by omega)
  · exact subtract₃ (t:=4*x) law (by simp) (by omega) (by omega) prior
  · apply dropMiddle law px (by omega)
    rw [show 4*x-1-x=3*x-1 by omega]
    exact gate
  · exact back
  · rw [show 4*x-x=3*x by omega]
    exact down₂ law (by omega) gate
  · exact prev
  · exact down₁ law (by omega) prior


private theorem fourthStrip {z : ℕ} (law : IsPSet L) (go : Seed L x h)
    (ez : z%2=0) (low : 2*n*(4*x)+4*x ≤ z-h) (up : z ≤ 2*n*(4*x)+8*x)
    (base : ¬ Q L x (4*x) (z-h))
    (gate : ∀ j : ℕ, j%2=1 → j < h → Q L x (3*x-1) (z-j))
    (prev : ∀ j : ℕ, j%2=1 → j < h → ¬ Q L x (4*x) (z-j-x))
    (oi : i%2=1) (ih : i < h) : Q L x (4*x) (z-i) := by
  have px := go.space.1
  have eh := go.eh
  have gap := go.gap
  suffices aux : ∀ w : ℕ, z-h < w → w < z → w%2=1 → Q L x (4*x) w from
    aux _ (by omega) (by omega) (by omega)
  intro w lo hi ow
  induction w using Nat.strong_induction_on with
  | h w earlier =>
    have g := gate (z-w) (by omega) (by omega)
    have p := prev (z-w) (by omega) (by omega)
    rw [show z-(z-w)=w by omega] at g p
    refine fourthHit (n:=n) law (by omega) go.ex ow (by omega) (by omega) g ?_ p
    by_cases startAt : w-1=z-h
    · rwa [startAt]
    exact down₃ law (by omega)
      (earlier (w-1-1) (by omega) (by omega) (by omega) (by omega))

/-- First forced strip just below (8n+5)x. -/
theorem fourthFive (law : IsPSet L) (ga : Seed L a h) (gx : Seed L (3*a) h)
    (extra : ¬ R L (3*a) h ∨ Q L (3*a) (4*(3*a)) (4*(3*a)-h))
    (pn : 0 < n) (oi : i%2=1) (ih : i < h) :
    Q L (3*a) (4*(3*a)) ((8*n+5)*(3*a)-i) := by
  obtain ⟨pa,gap⟩ := ga.space
  have eh := ga.eh
  have ea := ga.ex
  have eq : (8*n+5)*(3*a)=2*n*(4*(3*a))+5*(3*a) := by ring
  have es := evenMul gx.ex (8*n+5)
  refine fourthStrip (n:=n) law gx es (by omega) (by omega) ?_ ?_ ?_ oi ih
  · rcases extra with tripleWin | between
    · apply dropMiddle law (by omega) (by omega)
      rw [show 4*(3*a)-3*a=3*(3*a) by omega]
      have lower : (8*n+5)*(3*a)=(8*n+4)*(3*a)+3*a := by ring
      have lower' : (8*n+5)*(3*a)=(8*n+2)*(3*a)+3*(3*a) := by ring
      apply evenStep law (by omega) gx.ex (by omega) (by omega) (by omega) (by omega)
      · rw [show (8*n+5)*(3*a)-h-1=(8*n+5)*(3*a)-(h+1) by omega]
        exact down₂ law (by omega) (firstGate law pa ea pn (by omega) (by omega))
      · rw [show 3*(3*a)-3*a=2*(3*a) by omega]
        exact shiftSecond law gx tripleWin (by omega) (by omega)
      · rw [show (8*n+5)*(3*a)-h-3*a=(8*n+4)*(3*a)-h by omega]
        exact seedEven law gx (by omega) (by omega)
      · rw [show (8*n+5)*(3*a)-h-3*(3*a)=(8*n+2)*(3*a)-h by omega]
        exact seedEven law gx (by omega) (by omega)
    · have lower : (8*n+5)*(3*a)=(8*n+4)*(3*a)+3*a := by ring
      apply subtract₃ (t:=3*a) law (by simp) (by omega) (by omega)
      rw [show (8*n+5)*(3*a)-h-3*a=(8*n+4)*(3*a)-h by omega]
      exact seedBetween law gx between n
  · intro j oj jh
    exact firstGate law pa ea pn oj (by omega)
  · intro j oj jh
    exact start (j:=2*n) law (by omega) gx.ex (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)

/-- The second strip uses the first as a reply to subtracting x. -/
theorem fourthSeven (law : IsPSet L) (ga : Seed L a h) (gx : Seed L (3*a) h)
    (extra : ¬ R L (3*a) h ∨ Q L (3*a) (4*(3*a)) (4*(3*a)-h))
    (pn : 0 < n) (oi : i%2=1) (ih : i < h) :
    Q L (3*a) (4*(3*a)) ((8*n+7)*(3*a)-i) := by
  obtain ⟨pa,gap⟩ := ga.space
  have eh := ga.eh
  have eq : (8*n+7)*(3*a)=2*n*(4*(3*a))+7*(3*a) := by ring
  have es := evenMul gx.ex (8*n+7)
  refine fourthStrip (n:=n) law gx es (by omega) (by omega) ?_ ?_ ?_ oi ih
  · apply dropMiddle law (by omega) (by omega)
    rw [show 4*(3*a)-3*a=3*(3*a) by omega, show 8*n+7=4*(2*n+1)+3 by omega]
    exact seedProgression law gx (by omega)
  · intro j oj jh
    exact secondGate law ga oj jh
  · intro j oj jh
    apply subtract₃ (t:=3*a) law (by simp) (by omega) (by omega)
    have prior : (8*n+7)*(3*a)=(8*n+5)*(3*a)+2*(3*a) := by ring
    rw [show (8*n+7)*(3*a)-j-3*a-3*a=(8*n+5)*(3*a)-j by omega]
    exact fourthFive law ga gx extra pn oj jh

/-- Two shifted losses plus either a three-pile win or a third shifted
    loss suffice for *all* positive final multipliers. -/
theorem unboundedAt (law : IsPSet L) (ga : Seed L a h) (gx : Seed L (3*a) h)
    (extra : ¬ R L (3*a) h ∨ Q L (3*a) (4*(3*a)) (4*(3*a)-h))
    (pc : 0 < c) (pd : 0 < d) :
    Good (members [8*c*d*(3*a),4*d*(3*a),d*(3*a),d]) := by
  have pa := ga.space.1
  rw [fourthGood law pd (by omega) gx.ex pc]
  intro u pu _
  obtain ⟨n,rfl⟩ : ∃ n, u=n+1 := ⟨u-1,by omega⟩
  by_cases z : n=0
  · subst n
    exact noHighFour law gx.ex (by omega) (by omega)
  have pr : 8*(n+1)*(3*a)=(8*n+7)*(3*a)+3*a := by ring
  have big := Nat.mul_le_mul_right (3*a) (by omega : 7 ≤ 8*n+7)
  apply subtract₃ (t:=3*a) law (by simp) (by omega) (by omega)
  rw [show 8*(n+1)*(3*a)-1-3*a=(8*n+7)*(3*a)-1 by omega]
  have ph := ga.ph
  have eh := ga.eh
  exact fourthSeven law ga gx extra (by omega) (by decide) (by omega)

/-- Direct test with the fixed offset 2. -/
theorem shortTest (law : IsPSet L) (pa : 4 ≤ a) (ea : a%2=0)
    (small : Q L a (3*a) (7*a-2))
    (large : Q L (3*a) (3*(3*a)) (7*(3*a)-2))
    (extra : a%4=2 ∨ Q L (3*a) (4*(3*a)) (4*(3*a)-2))
    (pc : 0 < c) (pd : 0 < d) :
    Good (members [8*c*d*(3*a),4*d*(3*a),d*(3*a),d]) := by
  refine unboundedAt (h:=2) law ⟨ea,rfl,by decide,by omega,small⟩
    ⟨by omega,rfl,by decide,by omega,large⟩ ?_ pc pd
  rcases extra with mod | outcome
  · exact .inl (missTwo law (by omega) (by omega))
  exact .inr outcome

#print axioms fourthFive
#print axioms fourthSeven
#print axioms unboundedAt
#print axioms shortTest
end BCert.Chain
