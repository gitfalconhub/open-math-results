import Row12Scale

namespace BCert.Row12
open Multiset
variable {d n : ℕ} {S : Set ℕ}

/-- One of the restrictions in the full table has a short statement
    without any reference to its period. -/
theorem nine (good : Good S) (hd : 0<d) (one : d∈S) (two : 2*d∈S)
    (anchor : 72*d∈S) (hit : d*n∈S) (pn : 0<n) (div : 9 ∣ n) :
    n=36 ∨ n=72 := by
  by_cases late : 72<n
  · have h := filter72 good hd one two anchor hit late
    simp only [at72,decide_eq_true_eq] at h
    omega
  have g := pull good hd
  have t : 2 ∈ {x | d*x∈S} := by change d*2∈S;rwa [Nat.mul_comm]
  have u : 1 ∈ {x | d*x∈S} := by change d*1∈S;simpa using one
  have f := Two.obstruction g t u (by decide) (show n ∈ {x | d*x∈S} from hit)
    (by unfold Two.threshold;omega)
  omega

/-- The only multiples of 24d above 72d that escape the four-pile test. -/
theorem twentyfour (good : Good S) (hd : 0<d) (one : d∈S) (two : 2*d∈S)
    (anchor : 72*d∈S) (hit : d*n∈S) (hn : 72<n) (div : 24 ∣ n) :
    n=96 ∨ n=120 ∨ n=240 ∨ n=264 := by
  have h := filter72 good hd one two anchor hit hn
  simp only [at72,decide_eq_true_eq] at h
  omega

theorem sharp_nine : Good (members [72,36,2,1]) :=
  (first_switch (by decide : 0<9) (by decide) (by decide : 0<1)).mpr (by decide)

/-- Two successful single additions can already fail at the pair level. -/
theorem separate :
    Good (members [96,72,2,1]) ∧ Good (members [120,72,2,1]) ∧
    ¬Good (members [120,96,72,2,1]) := by
  refine ⟨(exact72 (by decide : 72<96)).mpr (by decide),
    (exact72 (by decide : 72<120)).mpr (by decide),?_⟩
  intro g
  obtain ⟨L,law⟩ := exists_game
  have pair := needed (s:=[120,96,72,2,1]) (t:=[120,96]) g
    (by decide) (by decide) (by decide) L law
  have rel := (PairWindow.subtract law 24 96 (by decide) (by decide)).mp pair
  have pos := (PairWindow.scaled_pair law (by decide : 0<24) (by decide : 0<4)).mpr
    (by decide)
  exact rel pos

#print axioms nine
#print axioms twentyfour
#print axioms sharp_nine
#print axioms separate
end BCert.Row12
