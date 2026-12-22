import JointLimit

/-! Evaluating each fixed periodic test at one sufficiently large integer
in its prescribed residue. Only the outer approximation remains infinite. -/

namespace BCert.Residues
variable {P : ℕ → Prop} {ξ : Residues} {d N x : ℕ}

theorem evaluate (hd : 0 < d) (step : ∀ n ≥ N, P (n+d) ↔ P n)
    (hx : N ≤ x) (hit : x ≡ ξ.val d [MOD d]) :
    Near ξ P ↔ P x := by
  have eq (y : ℕ) (hy : x ≤ y) (c : y ≡ ξ.val d [MOD d]) : P y ↔ P x := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hy).mp (hit.trans c.symm)
    rw [hk]
    exact repeatPeriod step x hx k
  constructor
  · intro H
    obtain ⟨y,hy,c,p⟩ := H d hd x
    exact (eq y hy.le c).mp p
  intro good m pm B
  have q := Nat.mul_pos pm hd
  let y := (m*d)*(B+x+1)+ξ.val (m*d)
  have big : B+x+1 ≤ (m*d)*(B+x+1) := by
    simpa using Nat.mul_le_mul_right (B+x+1) (show 1 ≤ m*d from q)
  have c : y ≡ ξ.val (m*d) [MOD m*d] := Nat.ModEq.modulus_mul_add
  exact ⟨y,by dsimp [y];omega,restrict c pm q (dvd_mul_right _ _),
    (eq y (by dsimp [y];omega) (restrict c hd q (dvd_mul_left _ _))).mpr good⟩

/-- Given any family of certified periods and thresholds for the rows,
the inner test for a simultaneous two-element extension takes just one
ordinary evaluation per proposed first addition. -/
theorem joint_evaluate (A : Finset ℕ) (pos : ∀ a ∈ A, 0<a)
    (period cut : ℕ → ℕ) (positive : ∀ u, 0<u → 0 < period u)
    (step : ∀ u, 0<u → ∀ n ≥ cut u, Joint A u (n+period u) ↔ Joint A u n) :
    (∃ T : Set ℕ, T.Infinite ∧ (∀ t ∈ T, 0<t ∧ t ∉ A) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Joint A a b) ↔
    ∃ ξ : Residues, Near ξ (fun u =>
      Joint A u (period u * cut u + ξ.val (period u))) := by
  have one (ζ : Residues) (u : ℕ) (pu : 0<u) :
      Near ζ (Joint A u) ↔ Joint A u (period u * cut u + ζ.val (period u)) := by
    have l : cut u ≤ period u * cut u := by
      simpa using Nat.mul_le_mul_right (cut u) (show 1 ≤ period u from positive u pu)
    exact evaluate (positive u pu) (step u pu) (by omega) Nat.ModEq.modulus_mul_add
  rw [joint_iff A pos]
  constructor
  · rintro ⟨ζ,H⟩
    refine ⟨ζ,fun m pm n => ?_⟩
    obtain ⟨u,h,c,p⟩ := H m pm n
    exact ⟨u,h,c,(one ζ u (by omega)).mp p⟩
  rintro ⟨ζ,H⟩
  refine ⟨ζ,fun m pm n => ?_⟩
  obtain ⟨u,h,c,p⟩ := H m pm n
  exact ⟨u,h,c,(one ζ u (by omega)).mpr p⟩

#print axioms evaluate
#print axioms joint_evaluate
end BCert.Residues
