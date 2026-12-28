import TailStrip
import ChainSubsets

/-!
An exact test with no restriction on the last ratio.
We work throughout with all moves on positive heap multisets.
-/
namespace BCert.Chain
open Magnify Multiset
variable {L : Set Pos} {x s c d b : ℕ}

/-- At multiples of four, after the first two special columns, only
    subtraction of one and subtraction of the middle pile can win. -/
theorem fourthRule (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (lo : 8 ≤ s) (hs : s%4=0) :
    Q L x (4*x) (s*x) ↔ ¬ Q L x (4*x) (s*x-1) ∧ ¬ Q L x (4*x) ((s-4)*x) := by
  have tall := Nat.mul_le_mul_right x lo
  rw [Nat.sub_mul]
  constructor
  · exact fun p => ⟨fun bad => down₃ law (by omega) bad p,
      fun bad => subtract₃ (t:=4*x) law (by simp) (by omega) (by omega) bad p⟩
  rintro ⟨miss,pr⟩
  refine evenStep law px ex (by omega) (by omega) (by omega) (evenMul ex s)
    miss ?_ ?_ pr
  · rw [show 4*x-x=3*x by omega]
    exact thirdEven law px ex (by omega) (by omega)
  · apply dropMiddle law px (by omega)
    rw [show 4*x-x=3*x by omega, show s*x-x=(s-1)*x by rw [Nat.sub_mul,one_mul]]
    exact thirdWide law px ex (by omega) (by omega) (by omega)

/-- The intervening multiple of four is forced, irrespective of the scale. -/
theorem fourthBetween (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (pc : 0 < c) :
    Q L x (4*x) ((8*c+4)*x) ↔ ¬ Q L x (4*x) (8*c*x) := by
  have eq : 2*c*(4*x)=8*c*x := by ring
  have mul : (8*c+4)*x=8*c*x+4*x := Nat.add_mul _ _ _
  have es := evenMul ex (8*c+4)
  have miss : ¬ Q L x (4*x) ((8*c+4)*x-1) :=
    start (j:=2*c) law (by omega) ex (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  rw [fourthRule law px ex (by omega) (by omega),show 8*c+4-4=8*c by omega]
  exact and_iff_right miss

/-- A single failed column rules out every subsequent choice in this family. -/
theorem fourthNext (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (pc : 0 < c) :
    Q L x (4*x) (8*(c+1)*x) ↔ ¬ Q L x (4*x) (8*(c+1)*x-1) ∧
      Q L x (4*x) (8*c*x) := by
  rw [fourthRule law px ex (by omega) (by omega),
    show 8*(c+1)-4=8*c+4 by omega,fourthBetween law px ex pc,not_not]

theorem fourthPrefix (law : IsPSet L) (px : 0 < x) (ex : x%2=0)
    (pc : 0 < c) :
    Q L x (4*x) (8*c*x) ↔
      ∀ i : ℕ, 0 < i → i ≤ c → ¬ Q L x (4*x) (8*i*x-1) := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases z : c=0
    · subst c
      rw [fourthRule law px ex (by omega) (by omega)]
      have bad : ¬ Q L x (4*x) ((8*(0+1)-4)*x) :=
        eraseUpper law (by omega) (Magnify.four law px ex)
      rw [and_iff_left bad]
      exact ⟨fun h i pi hi => by rw [show i=0+1 by omega]; exact h,
        fun h => h _ (by omega) le_rfl⟩
    rw [fourthNext law px ex (by omega),ih (by omega)]
    constructor
    · rintro ⟨last,prev⟩ i pi hi
      by_cases e : i=c+1
      · rw [e]; exact last
      exact prev i pi (by omega)
    · exact fun h => ⟨h _ (by omega) le_rfl, fun i pi hi => h i pi (by omega)⟩

/-- The test covers all fifteen nonempty subsets, at any common scale. -/
theorem fourthGood (law : IsPSet L) (pd : 0 < d) (px : 0 < x) (ex : x%2=0)
    (pc : 0 < c) :
    Good (members [8*c*d*x,4*d*x,d*x,d]) ↔
      ∀ i : ℕ, 0 < i → i ≤ c → ¬ Q L x (4*x) (8*i*x-1) := by
  rw [show 8*c*d*x=d*x*4*(2*c) by ring,show 4*d*x=d*x*4 by ring,
    chain_iff law pd px (by decide) (by omega) ex (by decide) (by omega),
    ← fourthPrefix law px ex pc]
  have scale := BacherScaling.scale_iff pd law
    (8*c*x ::ₘ 4*x ::ₘ x ::ₘ 1 ::ₘ 0)
  change (d*(8*c*x) ::ₘ d*(4*x) ::ₘ d*x ::ₘ d*1 ::ₘ 0 ∈ L) ↔
    Q L x (4*x) (8*c*x) at scale
  rw [show d*x*4*(2*c)=d*(8*c*x) by ring,show d*x*4=d*(4*x) by ring]
  simpa only [Nat.mul_one] using scale

/-- Any smaller positive last multiplier works too, even at a different scale. -/
theorem fourthDown {i : ℕ} (pb : 0 < b) (pd : 0 < d) (px : 0 < x)
    (ex : x%2=0) (pi : 0 < i) (ic : i ≤ c)
    (good : Good (members [8*c*d*x,4*d*x,d*x,d])) :
    Good (members [8*i*b*x,4*b*x,b*x,b]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [fourthGood law pd px ex (by omega)] at good
  rw [fourthGood law pb px ex pi]
  exact fun j pj ji => good j pj (by omega)

#print axioms fourthRule
#print axioms fourthBetween
#print axioms fourthNext
#print axioms fourthPrefix
#print axioms fourthGood
#print axioms fourthDown
end BCert.Chain
