import ElevenRows
import ScaledTests

/- The two off-grid slices used to rule out any periods missing a
   factor of eight or three beyond the aligned lower bound. -/
namespace BCert.Eleven

def Hit (n : ℕ) : Prop := Good (members [n,110,33])
def bit (r q : ℕ) : Bool := P r 10 q && P r 3 q && T r 10 q

theorem admission {r q : ℕ} (hr : Chosen r) (hq : 10≤q) :
    Hit (11*q+r) ↔ bit r q = true := by
  have pr : 0<r := by unfold Chosen at hr;omega
  obtain ⟨L,law⟩ := exists_game
  have seed : Good (members [110,33]) :=
    OddGood.base law (by decide : 0<11) (by decide : 10%6=4)
  have p := (Tests.two law (by decide : 33<110)).mp seed
  have u := pair_out law hr (show Side 3 by unfold Side;decide) q
  have v := pair_out law hr (show Side 10 by unfold Side;decide) q
  have w := triple_out law hr (show Row 10 by unfold Row;decide) q
  unfold Hit bit
  rw [Tests.three law (by decide : 33<110) (by omega : 110<11*q+r),and_iff_right p]
  simp only [Bool.and_eq_true,←u,←v,←w,and_assoc]
  rfl

theorem slice_two {q : ℕ} (hq : 60≤q) (modulus : q%480=55 ∨ q%480=295) :
    Hit (11*q+2) ↔ q%480=55 := by
  rw [admission (r:=2) (.inl rfl) (by omega)]
  unfold bit T P
  rw [if_neg (by omega : ¬q<60),show per 2=480 by decide]
  rcases modulus with m|m <;> rw [m,show q%60=55 by omega] <;> decide

theorem slice_seven {q : ℕ} (hq : 60≤q) (modulus : q%360=20 ∨ q%360=140) :
    Hit (11*q+7) ↔ q%360=20 := by
  rw [admission (r:=7) (.inr rfl) (by omega)]
  unfold bit T P
  rw [if_neg (by omega : ¬q<60),show per 7=360 by decide]
  rcases modulus with m|m <;> rw [m,show q%60=20 by omega] <;> decide

theorem witness_two (j : ℕ) :
    Hit (607+5280*(j+1)) ∧ ¬Hit (607+5280*(j+1)+2640) := by
  rw [show 607+5280*(j+1)=11*(55+480*(j+1))+2 by omega,
    show 11*(55+480*(j+1))+2+2640=11*(295+480*(j+1))+2 by omega,
    slice_two (by omega) (by omega),slice_two (by omega) (by omega)]
  omega

theorem witness_seven (j : ℕ) :
    Hit (227+3960*(j+1)) ∧ ¬Hit (227+3960*(j+1)+1320) := by
  rw [show 227+3960*(j+1)=11*(20+360*(j+1))+7 by omega,
    show 11*(20+360*(j+1))+7+1320=11*(140+360*(j+1))+7 by omega,
    slice_seven (by omega) (by omega),slice_seven (by omega) (by omega)]
  omega

#print axioms admission
#print axioms slice_two
#print axioms slice_seven
#print axioms witness_two
#print axioms witness_seven
end BCert.Eleven
