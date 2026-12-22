import OddGoodSeeds
import VerifyBook

/- A finite period check for the rows at 4,7,10,13,16. The largest lag
   is 16 and all proposed masks have period 160 from 20 on. -/
namespace BCert.OddGood.Small
open EvenRay (triple options)
open Multiset
variable {L : Set Pos} {b n : ℕ}

def EvenRow (b : ℕ) : Prop := b=4 ∨ b=10 ∨ b=16
def Row (b : ℕ) : Prop := b=4 ∨ b=7 ∨ b=10 ∨ b=13 ∨ b=16

theorem periodicT (b : ℕ) (high : 20≤n) : T b (n+160) = T b n := by
  unfold T
  rw [if_neg (by omega : ¬n+160<20),if_neg (by omega : ¬n<20),Nat.add_mod_right,
    show (n+160)%2=n%2 by omega]

theorem periodicP (b n : ℕ) : P b (n+160) = P b n := by
  unfold P
  rw [Nat.add_mod_right]

theorem cover {f : ℕ → Bool} {s p : ℕ} (pos : 0<p) (low : b < s)
    (window : (List.range' (b+1) (s+p-(b+1))).all f = true)
    (step : ∀ j≥s, f (j+p) = f j) (hn : b<n) : f n = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < s+p
    · exact List.all_eq_true.mp window n (memRange hn (by omega))
    have eq := step (n-p) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at eq
    exact eq.trans (ih (n-p) (by omega) (by omega))

private def trial (b n : ℕ) : Bool :=
  T b n == (!T (b-3) n && !T b (n-3) && !T b (n-b))

private def duel (b n : ℕ) : Bool := P b n == !P b (n-b)

set_option maxRecDepth 4096 in
private theorem row_step (hb : Row b) (hn : b<n) :
    T b n = (!T (b-3) n && !T b (n-3) && !T b (n-b)) := by
  unfold Row at hb
  suffices trial b n = true by simpa only [trial,beq_iff_eq] using this
  apply cover (f:=trial b) (s:=36) (p:=160) (by decide) (by omega) _ _ hn
  · rcases hb with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  intro j hj
  unfold trial
  rw [periodicT b (by omega), periodicT (b-3) (by omega),
    show j+160-3=j-3+160 by omega, periodicT b (by omega),
    show j+160-b=j-b+160 by omega, periodicT b (by omega)]

set_option maxRecDepth 4096 in
private theorem pair_step (hb : EvenRow b) (hn : b<n) : P b n = !P b (n-b) := by
  unfold EvenRow at hb
  suffices duel b n = true by simpa only [duel,beq_iff_eq] using this
  apply cover (f:=duel b) (s:=36) (p:=160) (by decide) (by omega) _ _ hn
  · rcases hb with rfl|rfl|rfl <;> decide +kernel
  intro j hj
  unfold duel
  rw [periodicP b j,show j+160-b=j-b+160 by omega,periodicP]

theorem triples (law : IsPSet L) (hb : b=1 ∨ Row b) (pn : 0<n) :
    triple L 3 b n ↔ T b n = true := by
  induction b using Nat.strong_induction_on generalizing n with
  | h b ih =>
    rcases hb with rfl|h
    · unfold triple
      rw [cons_swap n 1,cons_swap n 3]
      change BacherTriple.tri 1 3 n ∈ L ↔ _
      rw [BacherTriple.triple_outcome law (by decide : 0<3) pn]
      simp [T]
    have size : 3<b := by unfold Row at h;omega
    have child : b-3=1 ∨ Row (b-3) := by unfold Row at *;omega
    induction n using Nat.strong_induction_on with
    | h n prev =>
      by_cases e : n≤b
      · exact rows law h pn e
      have A : triple L 3 (b-3) n ↔ T (b-3) n = true := ih (b-3) (by omega) child pn
      have B : triple L 3 b (n-3) ↔ T b (n-3) = true := prev (n-3) (by omega) (by omega)
      have C : triple L 3 b (n-b) ↔ T b (n-b) = true := prev (n-b) (by omega) (by omega)
      have D := row_step h (by omega : b<n)
      rw [options law (by decide : 0<3) size (by omega : b<n),D]
      simp only [A,B,C]
      simp [and_assoc]

theorem pair_out (law : IsPSet L) (hb : EvenRow b) (pn : 0<n) :
    PairWindow.pair n b ∈ L ↔ P b n = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n≤b
    · exact pairs law hb pn e
    have pb : 0<b := by unfold EvenRow at hb;omega
    have sub := PairWindow.subtract law (n-b) b (by omega) pb
    rw [Nat.sub_add_cancel (by omega)] at sub
    rw [sub,pair_step hb (by omega)]
    exact (not_congr (ih (n-b) (by omega) (by omega))).trans (by simp)

#print axioms triples
#print axioms pair_out
end BCert.OddGood.Small
