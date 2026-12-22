import RayBarrier
import EvenRay
import PairHorizon

/- Unconditional statements for even a and b congruent to 1 or -1
   modulo a. All references to the pair census below are to definitions
   or general proofs, never to the computed tables. -/
namespace BCert.RayProjection
open Single
open LocalWindow (Recurrent)
open PairWindow (pair)
variable {L : Set Pos} {a b u p x : ℕ}

theorem ray_of (ha : 2 ≤ a) (lt : a < b) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) : Ray a b := by
  refine ⟨ha,lt,even,ray,?_⟩
  intro L law n hn
  exact EvenRay.period_sharp law ha even (by omega : 0<b) ray hn

theorem recover_gate : Recurrent [b,a] ↔ Both a b := by
  constructor
  · intro recurs M
    obtain ⟨x,big,hit,ok⟩ := recurs M
    exact ⟨x,big,hit,ok a (by simp),ok b (by simp)⟩
  intro good M
  obtain ⟨x,big,hit,l,r⟩ := good M
  refine ⟨x,big,hit,?_⟩
  intro i m
  simp at m
  rcases m with rfl|rfl
  · exact r
  exact l

/-- One window of length 2a handles the unboundedness question and
    the two-anchor test. Neither window needs the pair with b. -/
theorem two_tests (law : IsPSet L) (ha : 2 ≤ a) (lt : a < b) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) (g : Good (members [b,a])) :
    (Unbounded [b,a] ↔ ∃ u, Window a b u ∧ Column L a b u) ∧
    (Recurrent [b,a] ↔ ∃ u, Window a b u ∧ Column L a b u ∧ Safe a u) := by
  have h := ray_of ha lt even ray
  exact ⟨infinite_choices law h g,recover_gate.trans (safe_choices law h g)⟩

/-- Necessary and sufficient condition for an eventual period, provided
    the starting pair has arbitrarily large individual additions. -/
theorem period_iff (law : IsPSet L) (ha : 2 ≤ a) (lt : a < b) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) (g : Good (members [b,a])) (many : Unbounded [b,a]) :
    Period a b p ↔ 2*b ∣ p ∧ Symmetry L a b p :=
  period_test law (ray_of ha lt even ray) g many

theorem power (ha : 2 ≤ a) (lt : a < b) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) (g : Good (members [b,a])) (many : Unbounded [b,a])
    {j : ℕ} (pow : a=2^j) : Period a b p ↔ 2*a*b ∣ p :=
  power_period (ray_of ha lt even ray) g many pow

theorem four (lt : 4 < b) (odd : b%2=1) (g : Good (members [b,4]))
    (many : Unbounded [b,4]) : Period 4 b p ↔ 8*b ∣ p :=
  power (by decide : 2 ≤ 4) lt (by decide) (by omega) g many (by decide : 4=2^2)

/-- If the two-anchor test fails despite unlimited individual choices,
    the residue, the entire late rule, and its least period are forced. -/
theorem blocked (law : IsPSet L) (ha : 2 ≤ a) (lt : a < b) (even : a%2=0)
    (ray : b%a=1 ∨ b%a=a-1) (g : Good (members [b,a]))
    (many : Unbounded [b,a]) (fail : ¬Recurrent [b,a]) :
    Copies.Bounded (members [b,a]) ∧
    (∀ x ≥ b*(3*a+b), Extends [b,a] x ↔ x ≡ a/2 [MOD 2*a] ∧ pair x b ∈ L) ∧
    (∀ p, Period a b p ↔ 2*a*b ∣ p) := by
  have h := ray_of ha lt even ray
  have f := mt recover_gate.mpr fail
  exact ⟨LocalWindow.obstruction (by omega) lt fail,
    fun _ big => exact_tail law h g many f big,fun _ => sharp_if_blocked h g many f⟩

#print axioms ray_of
#print axioms recover_gate
#print axioms two_tests
#print axioms period_iff
#print axioms power
#print axioms four
#print axioms blocked
end BCert.RayProjection
