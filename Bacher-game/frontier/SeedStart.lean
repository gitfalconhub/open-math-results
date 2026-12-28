import TailStrip

/-! A single shifted loss initializes a complete family of positions. -/
namespace BCert.Chain
open Magnify
open PairWindow (pair)
variable {L : Set Pos} {x s h : ℕ}

structure Seed (L : Set Pos) (x h : ℕ) : Prop where
  ex : x%2=0
  eh : h%2=0
  ph : 0 < h
  gap : h < x
  seven : Q L x (3*x) (7*x-h)

theorem Seed.space (go : Seed L x h) : 4 ≤ x ∧ h+1 < x := by
  obtain ⟨ex,eh,ph,gap,_⟩ := go
  omega

/-- The three-pile test at offset h repeats with alternating signs. -/
theorem shiftR (law : IsPSet L) (go : Seed L x h) (first : ¬ R L x h) (ps : 0 < s) :
    R L x (s*x-h) ↔ s%2=0 := by
  have px : 0 < x := lt_trans go.ph go.gap
  have ph := go.ph
  have gap := go.gap
  have eh := go.eh
  have ex := go.ex
  have tall : x ≤ s*x := by simpa using Nat.mul_le_mul_right x ps
  have ev := evenMul ex s
  rw [evenR law px (by omega) ex (by omega)]
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases one : s=1
    · subst s
      rw [one_mul]
      have miss := first
      rw [evenR law px ph ex eh] at miss
      have a := PairWindow.subtract law (x-h) h (by omega) ph
      have b := PairWindow.subtract law h (x-h) ph (by omega)
      rw [show x-h+h=x by omega,PairWindow.swap (x-h) h] at a
      rw [show h+(x-h)=x by omega] at b
      exact iff_of_false (fun bad => miss (a.mpr (b.mp bad))) (by decide)
    have sum : (s-1)*x+x=s*x := by
      rw [←Nat.succ_mul,show (s-1).succ=s by omega]
    have high : x ≤ (s-1)*x := by simpa using Nat.mul_le_mul_right x (by omega : 1 ≤ s-1)
    have prev : pair x ((s-1)*x-h) ∈ L ↔ (s-1)%2=0 :=
      ih (s-1) (by omega) (by omega) high (evenMul ex _)
    rw [show s*x-h=((s-1)*x-h)+x by omega,add law px (by omega)]
    change (¬ pair x ((s-1)*x-h) ∈ L) ↔ _
    rw [prev]
    omega

theorem shiftDuplicate (law : IsPSet L) (go : Seed L x h) (first : ¬ R L x h)
    (big : 3 ≤ s) (odd : s%2=1) : Q L x x (s*x-h) := by
  have tall := Nat.mul_le_mul_right x big
  obtain ⟨lo,gap⟩ := go.space
  have ex := go.ex
  have eh := go.eh
  have ev := evenMul ex s
  have sum : (s-1)*x+x=s*x := by
    rw [←Nat.succ_mul,show (s-1).succ=s by omega]
  apply duplicate law (by omega) (by omega)
  · exact down₂ law (by omega) (maxP law (by omega) (by omega) (by omega)
      (by omega) (by omega))
  · rw [shiftR law go first (by omega)]
    omega
  · exact down₁ law (by omega) (evenBand (j:=s-1) law (by omega) ex
      (by omega) (by omega) (by omega) (by omega) (by omega))
  · rw [show s*x-h-x=(s-1)*x-h by omega]
    exact Magnify.erase law (by omega) ((shiftR law go first (by omega)).mpr (by omega))

theorem shiftSecond (law : IsPSet L) (go : Seed L x h) (first : ¬ R L x h)
    (big : 3 ≤ s) (odd : s%2=1) : ¬ Q L x (2*x) (s*x-h) := by
  have px := go.space.1
  apply dropMiddle law (by omega) (by omega)
  rw [show 2*x-x=x by omega]
  exact shiftDuplicate law go first big odd

/-- For h=2 the extra small test follows from the residue x mod 4. -/
theorem missTwo (law : IsPSet L) (lo : 6 ≤ x) (hx : x%4=2) : ¬ R L x 2 := by
  rw [evenR law (by omega) (by decide) (by omega) (by decide)]
  have base : pair 2 (x-2) ∈ L := by
    rw [show x-2=(x/2-1)*2 by omega]
    exact ratio law (by decide) (by omega) (by omega)
  have t := PairWindow.subtract law (x-2) 2 (by omega) (by decide)
  rw [show x-2+2=x by omega,PairWindow.swap (x-2) 2] at t
  exact fun bad => t.mp bad base

#print axioms shiftR
#print axioms shiftDuplicate
#print axioms shiftSecond
#print axioms missTwo
end BCert.Chain
