import SecondReverse
import SecondPattern

/-! Neither alternating six-bit word is possible on this interval.
The number of changes counts the five adjacent pairs, in both directions. -/
namespace BCert.Row12.SecondStrip

open Travel BCert.Row12.Warm Early Progression Ends LeftCertificate BCert.Window
variable {L : Set Pos} {k : ℕ}

def opposite (v : ℕ → Prop) : Prop :=
  ∀ t, 8 ≤ t → t ≤ 13 → (v t ↔ t%2=1)

theorem second_reverse (law : IsPSet L) (h : 465585120 ∣ k+1) :
    ¬opposite (Travel.sample L k 2) := by
  have g := Nat.le_of_dvd (by omega : 0 < k+1) h
  have align : modulus ∣ 2*(k+1) := by unfold modulus;omega
  have ok := corners law (by omega : 1000 ≤ 2*(k+1)) align
  intro v
  apply reversed _ ok
  intro z hz
  apply signed
  simp only [request,decide_eq_true_eq] at hz
  have w := v ((z-32)/2) (by omega) (by omega)
  unfold Travel.sample slot at w
  simp only [cells,beq_iff_eq]
  rw [show 2*(k+1)-2=2*k by omega,
      show 4*(2*(k+1))+z-40=2*k*(2*2)+2*((z-32)/2) by omega,w]
  omega

theorem full {v : Word} {a n : ℕ} (h : n ≤ changes v a n) :
    ∀ j, j ≤ n → (v (a+j) ↔ (v a ↔ j%2=0)) := by
  have one (t : ℕ) : delta v t ≤ 1 := by unfold delta;split <;> omega
  have upper (m : ℕ) : changes v a m ≤ m := by
    unfold changes
    induction m with
    | zero => exact le_rfl
    | succ m ih => rw [Window.total];have := one (a+m);omega
  induction n with
  | zero =>
    intro j hj
    simp [show j=0 by omega]
  | succ n ih =>
    change n+1 ≤ changes v a n + delta v (a+n) at h
    have := one (a+n)
    have f := ih (by omega)
    intro j hj
    by_cases e : j ≤ n
    · exact f j e
    rw [show j=n+1 by omega]
    have ne : ¬(v (a+n) ↔ v (a+(n+1))) := by
      intro eq
      have up := upper n
      rw [delta,if_pos (show v (a+n) ↔ v (a+n+1) from eq)] at h
      omega
    have p : (n+1)%2=0 ↔ ¬ n%2=0 := by omega
    rw [p]
    have z := f n le_rfl
    tauto

theorem at_most_four (law : IsPSet L) (h : 465585120 ∣ k+1) :
    changes (Travel.sample L k 2) 8 5 ≤ 4 := by
  by_contra! g
  have q := full (show 5 ≤ changes (Travel.sample L k 2) 8 5 by omega)
  by_cases v : Travel.sample L k 2 8
  · apply second law h
    intro t low high
    have r := q (t-8) (by omega)
    rw [show 8+(t-8)=t by omega,iff_true_intro v,true_iff] at r
    rw [r]
    omega
  apply second_reverse law h
  intro t low high
  have r := q (t-8) (by omega)
  rw [show 8+(t-8)=t by omega,iff_false_intro v,false_iff] at r
  rw [r]
  omega

#print axioms second_reverse
#print axioms full
#print axioms at_most_four

end BCert.Row12.SecondStrip
