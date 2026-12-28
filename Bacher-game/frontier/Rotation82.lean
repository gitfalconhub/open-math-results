import RotationData

namespace BCert.Single

variable {m k p d : ℕ}

/-- Every eventual period of the unrestricted addition indicator
    for a common scaling of a good pair through 82 contains the
    entire least common multiple of the two doubled piles. -/
theorem pair_scaled_full (pm : 0 < m) (lt : m < k) (le : k ≤ 82)
    (good : Good (members [k,m])) (pd : 0 < d)
    (step : ∃ M : ℕ, ∀ y ≥ M, Extends [d*k,d*m] (y+p) ↔ Extends [d*k,d*m] y) :
    Nat.lcm (2*(d*k)) (2*(d*m)) ∣ p := by
  obtain ⟨_,_,base,valid,book⟩ := LocalWindow.rotation_data
  exact LocalWindow.rotationBook_ok base valid book pm lt le good pd step

/-- The through-82 conclusion for the original, unscaled indicator. -/
theorem pair_full (pm : 0 < m) (lt : m < k) (le : k ≤ 82)
    (good : Good (members [k,m]))
    (step : ∃ M : ℕ, ∀ y ≥ M, Extends [k,m] (y+p) ↔ Extends [k,m] y) :
    Nat.lcm (2*k) (2*m) ∣ p := by
  simpa using pair_scaled_full pm lt le good (by decide : 0 < 1)
    (p:=p) (by simpa using step)

/-- Equivalent unbounded formulation using the larger entry of the
    pair after division by its common factor. -/
theorem pair_reduced_full (pm : 0 < m) (lt : m < k) (le : k / Nat.gcd k m ≤ 82)
    (good : Good (members [k,m]))
    (step : ∃ M : ℕ, ∀ y ≥ M, Extends [k,m] (y+p) ↔ Extends [k,m] y) :
    Nat.lcm (2*k) (2*m) ∣ p := by
  let g := Nat.gcd k m
  let a := k/g
  let b := m/g
  have pg : 0 < g := Nat.gcd_pos_of_pos_right k pm
  have ea : g*a = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eb : g*b = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have pb : 0 < b := Nat.pos_of_ne_zero (by intro h;rw [h,Nat.mul_zero] at eb;omega)
  have ba : b < a := Nat.lt_of_mul_lt_mul_left (by rw [eb,ea];exact lt : g*b < g*a)
  have seed : Good (members [a,b]) := by
    apply (scaled_members pg (show [a,b].Nodup by simp;omega)).mp
    simpa only [List.map_cons,List.map_nil,ea,eb] using good
  have hit := pair_scaled_full pb ba le seed pg (p:=p) (by simpa only [ea,eb] using step)
  rwa [ea,eb] at hit

#print axioms pair_scaled_full
#print axioms pair_full
#print axioms pair_reduced_full
end BCert.Single
