import RayGame

/-!
# Propagating a three-heap loss over a pair of earlier tests

We use the multiset convention of Sudharsan Rajendiran's formulation of
Roland Bacher's MathOverflow 401753 and the three-option recurrence of
`BCert.EvenRay.options`. The direct subtraction below follows the move
in the proof of `ban` in RayGame.lean. No even-anchor assumption is used.
-/

namespace BCert.PairedMiss
open Multiset EvenRay
variable {L : Set Pos} {a b z : ℕ}

private theorem shift (law : IsPSet L) (ha : 0 < a) (hz : 0 < z)
    (hit : triple L a b z) : ¬ triple L a b (z+a) := by
  have m : Move ((z+a) ::ₘ b ::ₘ a ::ₘ 0) (z ::ₘ b ::ₘ a ::ₘ 0) :=
    ⟨z+a,a,cons_le_cons _ (singleton_le.mpr (by simp)),ha,by omega,
      by rw [if_neg (show z+a≠a by omega),erase_cons_head,Nat.add_sub_cancel]⟩
  exact fun yes => (law _).mp yes _ m hit

/-- Failure of both possible continuations forces two simultaneous failures
    two rows earlier. The first failure also comes with a positive witness
    in the intermediate row. There is no lower bound on z besides positivity. -/
theorem paired_miss (law : IsPSet L) (ha : 0 < a) (hb : 2*a < b) (hz : 0 < z)
    (hit : triple L a b z) (no₁ : ¬ triple L a b (z+b+a))
    (no₂ : ¬ triple L a b (z+2*b)) :
    triple L a (b-a) (z+b+a) ∧ ¬ triple L a (b-2*a) (z+b+a) ∧
      ¬ triple L a (b-2*a) (z+2*b-2*a) := by
  have row {n : ℕ} := options (n:=n) (L:=L) (a:=a) (b:=b) law ha (by omega)
  have mid {n : ℕ} := options (n:=n) (L:=L) (a:=a) (b:=b-a) law ha (by omega)
  have x : ¬ triple L a b (z+b) := by
    intro yes
    exact ((row (by omega : b < z+b)).mp yes).2.2 (by simpa using hit)
  have w : triple L a (b-a) (z+b+a) := by
    by_contra absent
    apply no₁
    apply (row (by omega : b < z+b+a)).mpr
    refine ⟨absent,by simpa using x,?_⟩
    rw [show z+b+a-b=z+a by omega]
    exact shift law ha hz hit
  have info := (mid (by omega : b-a < z+b+a)).mp w
  rw [show b-a-a=b-2*a by omega,Nat.add_sub_cancel] at info
  refine ⟨w,info.1,?_⟩
  intro u
  have wm : triple L a (b-a) (z+2*b-a) := by
    apply (mid (by omega : b-a < z+2*b-a)).mpr
    rw [show b-a-a=b-2*a by omega,show z+2*b-a-a=z+2*b-2*a by omega,
      show z+2*b-a-(b-a)=z+b by omega]
    refine ⟨?_,?_,info.2.1⟩
    · rw [show z+2*b-a=z+2*b-2*a+a by omega]
      exact shift law ha (by omega) u
    intro m
    have forb := ((mid (by omega : b-a < z+2*b-2*a)).mp m).1
    rw [show b-a-a=b-2*a by omega] at forb
    exact forb u
  apply no₂
  apply (row (by omega : b < z+2*b)).mpr
  refine ⟨?_,?_,by rwa [show z+2*b-b=z+b by omega]⟩
  · intro m
    have forb := ((mid (by omega : b-a < z+2*b)).mp m).2.2
    rw [show z+2*b-(b-a)=z+b+a by omega] at forb
    exact forb w
  intro v
  exact ((row (by omega : b < z+2*b-a)).mp v).1 wm

theorem step (law : IsPSet L) (ha : 0 < a) (hb : 2*a < b) (hz : 0 < z)
    (hit : triple L a b z)
    (pair : triple L a (b-2*a) (z+b+a) ∨ triple L a (b-2*a) (z+2*b-2*a)) :
    triple L a b (z+b+a) ∨ triple L a b (z+2*b) := by
  by_cases first : triple L a b (z+b+a)
  · exact .inl first
  right
  by_contra last
  have miss := paired_miss law ha hb hz hit first last
  exact pair.elim miss.2.1 miss.2.2

#print axioms paired_miss
#print axioms step
end BCert.PairedMiss
