import ScaledFloor
import ElevenCases

/- The two residue slices at scale eleven rule out any uniform
   multiplier below 1440. This lower bound needs no upper estimate. -/
namespace BCert.Eleven
open FullScale (Period)
variable {p h : ℕ}

theorem lower (hyp : Period 11 3 10 p) : 15840 ∣ p := by
  have base : 660 ∣ p := FullScale.factor (by decide : 0<11) (by decide) rfl hyp
  obtain ⟨t,rfl⟩ := base
  obtain ⟨N,step⟩ := hyp
  have roll (x : ℕ) (hx : N≤x) (yes : Hit x) (j : ℕ) : Hit (x+660*t*j) := by
    induction j with
    | zero => simpa using yes
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (step _ (by omega)).mpr ih
  have no4 (j : ℕ) : (t*j)%8≠4 := by
    intro bad
    have hit := roll _ (by omega : N≤607+5280*(N+1)) (witness_two N).1 j
    let q := 55+480*(N+1)+60*(t*j)
    have e : q%480=295 := by unfold q;omega
    rw [show 607+5280*(N+1)+660*t*j=11*q+2 by unfold q;ring] at hit
    have := (slice_two (q:=q) (by unfold q;omega) (Or.inr e)).mp hit
    omega
  have no1 (j : ℕ) : (t*j)%6≠2 := by
    intro bad
    have hit := roll _ (by omega : N≤227+3960*(N+1)) (witness_seven N).1 j
    let q := 20+360*(N+1)+60*(t*j)
    have e : q%360=140 := by unfold q;omega
    rw [show 227+3960*(N+1)+660*t*j=11*q+7 by unfold q;ring] at hit
    have := (slice_seven (q:=q) (by unfold q;omega) (Or.inr e)).mp hit
    omega
  have d8 : 8 ∣ t := by
    have u := no4 1
    have v := no4 2
    have w := no4 4
    omega
  have d3 : 3 ∣ t := by
    have u := no1 2
    have v := no1 4
    omega
  omega

theorem multiples_eleven (hh : 0<h) (hyp : Period (h*11) 3 10 p) : h*15840 ∣ p := by
  have g := FullScale.factor (Nat.mul_pos hh (by decide)) (by decide) rfl hyp
  obtain ⟨t,e⟩ := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right h 11) _) g
  rw [e] at hyp ⊢
  exact Nat.mul_dvd_mul_left h (lower (FullScale.descends (by decide) hh (by decide) hyp))

theorem necessary (hyp : ∀ k>0, Period k 3 10 (k*p)) : 1440 ∣ p := by
  have z := lower (hyp 11 (by decide))
  omega

#print axioms lower
#print axioms multiples_eleven
#print axioms necessary
end BCert.Eleven
