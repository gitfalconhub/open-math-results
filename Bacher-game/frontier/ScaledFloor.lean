import ScaledTests
import OffExact

/- An unrestricted period descends to every smaller common scale.
   This also gives a lower bound for all odd anchors in the family. -/
namespace BCert.FullScale
variable {a d k h p : ℕ}

/-- Here n ranges over all large fresh heaps, without a divisibility test. -/
def Period (k a d p : ℕ) : Prop :=
  ∃ N, ∀ n≥N, Good (members [n+p,k*d,k*a]) ↔ Good (members [n,k*d,k*a])

theorem factor (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (period : Period k a d p) : k*(2*a*d) ∣ p := by
  obtain ⟨N,step⟩ := period
  obtain ⟨L,law⟩ := exists_game
  have pa : 0<a := by omega
  have pd : 0<d := by omega
  have ha := Nat.mul_pos hk pa
  let x := k*(2*a*d*(N+1))
  have px : 0<x := Nat.mul_pos hk (Nat.mul_pos (Nat.mul_pos (by omega) pd) (by omega))
  have hx : N≤x := by
    have := Nat.le_mul_of_pos_left (N+1) (show 0<k*(2*a*d) from
      Nat.mul_pos hk (Nat.mul_pos (by omega) pd))
    rw [Nat.mul_assoc] at this
    exact (Nat.le_succ N).trans this
  have div : 2*(k*a) ∣ x := ⟨d*(N+1),by unfold x;ring⟩
  have big : k*a < k*d := Nat.mul_lt_mul_of_pos_left (by omega) hk
  have high : k*d < x := by
    have dt : 2*(k*d) ∣ x := ⟨a*(N+1),by unfold x;ring⟩
    have := Nat.le_of_dvd px dt
    omega
  have roll (j : ℕ) : Good (members [x+p*j,k*d,k*a]) := by
    induction j with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero]
      exact OddFamily.every_aligned hk oa hd (by omega : 0<N+1)
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc, step _ (by omega)]
      exact ih
  have align : ∀ c ∈ ({k*a} : Finset ℕ), 2*c ∣ p := by
    refine PairWindow.aligned law (S:={k*a}) (x:=x) (by simpa using ha) px ?_ ?_
    · simpa using div
    intro j c hc
    have e : c=k*a := by simpa using hc
    subst c
    exact ((Tests.three law big (by omega : k*d < x+p*j)).mp (roll j)).2.2.1
  obtain ⟨t,e⟩ := dvd_trans (show k ∣ 2*(k*a) from ⟨2*a,by ring⟩) (align (k*a) (by simp))
  have red : 2*a*d ∣ t := by
    refine (OddFamily.least hk oa hd t).mp ⟨N,?_⟩
    intro n hn
    rw [Nat.mul_add,←e,step _ (le_trans hn (Nat.le_mul_of_pos_left n hk))]
  rw [e]
  exact Nat.mul_dvd_mul_left k red

theorem descends (hk : 0<k) (hh : 0<h) (lt : a<d)
    (step : Period (h*k) a d (h*p)) : Period k a d p := by
  obtain ⟨N,e⟩ := step
  refine ⟨N+k*d+1,?_⟩
  intro n hn
  have g := Nat.mul_lt_mul_of_pos_left lt hk
  have atn := e (h*n) (le_trans (show N≤n by omega) (Nat.le_mul_of_pos_left n hh))
  rw [←Nat.mul_add, Nat.mul_assoc h k d,Nat.mul_assoc h k a,
    Tests.scale_three hh g (by omega),Tests.scale_three hh g (by omega)] at atn
  exact atn

theorem multiples_two (hh : 0<h) (step : Period (h*2) 3 10 p) : h*240 ∣ p := by
  have g := factor (Nat.mul_pos hh (by decide)) (by decide) rfl step
  obtain ⟨t,e⟩ := dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right h 2) _) g
  rw [e] at step ⊢
  exact Nat.mul_dvd_mul_left h ((OffGrid.least t).mp (descends (by decide) hh (by decide) step))

#print axioms factor
#print axioms descends
#print axioms multiples_two
end BCert.FullScale
