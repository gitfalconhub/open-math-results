import Mathlib

/-!
A local obstruction for any sequence of eight numbers. If all eight
integer parts are odd, their second differences cannot
stay just above a fixed even integer. This is used at stride 12.
-/
namespace BCert.Chain

private theorem lock_step {q r s t b : ℕ} {Q R S T : ℚ}
    (q0 : (q : ℚ) ≤ Q ∧ Q < q+1) (r0 : (r : ℚ) ≤ R ∧ R < r+1)
    (s0 : (s : ℚ) ≤ S ∧ S < s+1) (t0 : (t : ℚ) ≤ T ∧ T < t+1)
    (q1 : q%2=1) (r1 : r%2=1) (s1 : s%2=1) (t1 : t%2=1)
    (d : 2*(b : ℚ)+1/4 ≤ Q+S-2*R ∧ Q+S-2*R ≤ 2*(b : ℚ)+1/3)
    (e : 2*(b : ℚ)+1/4 ≤ R+T-2*S ∧ R+T-2*S ≤ 2*(b : ℚ)+1/3) :
    r + t = 2*s + 2*b := by
  have f : 2*r+2*b < q+s+2 := by
    have h : 2*(r : ℚ)+2*b < q+(s : ℚ)+2 := by
      linarith only [q0.2, r0.1, s0.2, d.1]
    exact_mod_cast h
  have g : 2*s+2*b < r+t+2 := by
    have h : 2*(s : ℚ)+2*b < r+(t : ℚ)+2 := by
      linarith only [r0.2, s0.1, t0.2, e.1]
    exact_mod_cast h
  have combo : q+2*t < 3*s+6*b+4 := by
    have h : (q : ℚ)+2*t < 3*(s : ℚ)+6*b+4 := by
      linarith only [q0.1, s0.2, t0.1, d.2, e.2]
    exact_mod_cast h
  omega

theorem eight_parity {b : ℕ} (F : ℕ → ℚ) (v : ℕ → ℕ)
    (bounds : ∀ i, i ≤ 7 → (v i : ℚ) ≤ F i ∧ F i < v i + 1)
    (bend : ∀ i, i ≤ 5 →
      2*(b : ℚ)+1/4 ≤ F i + F (i+2)-2*F (i+1) ∧
      F i + F (i+2)-2*F (i+1) ≤ 2*(b : ℚ)+1/3) :
    ∃ i, i ≤ 7 ∧ v i % 2 = 0 := by
  by_contra no
  have odd (i : ℕ) (hi : i ≤ 7) : v i % 2 = 1 := by
    by_contra bad
    exact no ⟨i,hi,by omega⟩
  have rigid (i : ℕ) (hi : i ≤ 4) : v (i+1) + v (i+3) = 2*v (i+2)+2*b :=
    lock_step (bounds i (by omega)) (bounds (i+1) (by omega)) (bounds (i+2) (by omega))
      (bounds (i+3) (by omega)) (odd i (by omega)) (odd (i+1) (by omega))
      (odd (i+2) (by omega)) (odd (i+3) (by omega)) (bend i (by omega))
      (bend (i+1) (by omega))
  have fixed : v 1 + v 7 = 2*v 4 + 18*b := by
    have a := rigid 0 (by decide)
    have b0 := rigid 1 (by decide)
    have c := rigid 2 (by decide)
    have d := rigid 3 (by decide)
    have e := rigid 4 (by decide)
    norm_num at a b0 c d e
    omega
  have same : (v 1 : ℚ) + (v 7 : ℚ) = 2*(v 4 : ℚ)+18*b := by exact_mod_cast fixed
  have a := (bend 1 (by decide)).1
  have c := (bend 2 (by decide)).1
  have d := (bend 3 (by decide)).1
  have e := (bend 4 (by decide)).1
  have f := (bend 5 (by decide)).1
  norm_num at a c d e f
  linarith only [a,c,d,e,f,same,(bounds 1 (by decide)).2,(bounds 4 (by decide)).1,
    (bounds 7 (by decide)).2]

#print axioms eight_parity
end BCert.Chain
