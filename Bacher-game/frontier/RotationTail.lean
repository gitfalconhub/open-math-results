import Rotate

namespace BCert.Single
open PairWindow
variable {L : Set Pos} {s : List ℕ} {M p a x : ℕ}

/-- A missing factor of three obliges *every* successful point in the
    tail to pass all tripled pair rotations, with no choice of scale or
    congruence class in the hypotheses. -/
theorem tripled_tail (law : IsPSet L) (pos : ∀ b ∈ s, 0 < b) (mem : a ∈ s)
    (step : ∀ y ≥ M, Extends s (y+p) ↔ Extends s y)
    (miss : ¬ 2*(s.toFinset.lcm id) ∣ p)
    (big : M ≤ x) (hit : Extends s x) (t : ℕ) :
    pair (3*a) (3*x+t*(2*s.toFinset.lcm id)) ∈ L := by
  let R := s.toFinset.lcm id
  have pp : 0 < p := Nat.pos_of_ne_zero (fun e => miss (by rw [e];simp))
  have bound (b : ℕ) (hb : b ∈ s) : 2*b ∣ 3*p :=
    Fibers.progression (Z:=True) law (pos b hb) hit.1
      (fun i => iff_true_intro (pair_hits law hb hit step big i))
  obtain ⟨q,eq⟩ := (dvd_trans (dvd_mul_right _ _) (bound a mem) : 2 ∣ 3*p)
  have dv : R ∣ q := by
    rw [Finset.lcm_dvd_iff]
    intro b hb
    have g := bound b (List.mem_toFinset.mp hb)
    rw [eq] at g
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp g
  have pr : 0 < R := Nat.pos_of_ne_zero (by
    intro e
    rw [e,zero_dvd_iff] at dv
    omega)
  have da : a ∣ R := Finset.lcm_dvd_iff.mp (dvd_refl (s.toFinset.lcm id))
    a (List.mem_toFinset.mpr mem)
  have full : 2*R ∣ 3*p := by rw [eq];exact Nat.mul_dvd_mul_left _ dv
  by_contra bad
  have forced := rotate_at_scale (d:=1) (p:=p) (z:=x) law (by decide)
    (pos a mem) hit.1 hit.1 da pr (by simpa only [one_mul] using full)
    (by simpa only [one_mul] using pair_hits law mem hit step big)
    Nat.ModEq.rfl bad
  apply miss
  simpa only [one_mul] using forced

#print axioms tripled_tail
end BCert.Single
