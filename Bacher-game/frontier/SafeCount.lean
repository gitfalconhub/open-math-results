import BadBases

namespace BCert.Box

open scoped Classical

/-- Count the safe translated residues on consecutive complete blocks of length p. -/
private theorem safeBlocks {p : ℕ} (hp : p.Prime) (gt : 5 < p) (d a m : ℕ) :
    ∃ s : Finset ℕ, m*p ≤ s.card + m*(27*(d+1)) ∧
      ∀ r ∈ s, a ≤ r ∧ r < a + m*p ∧ SafePair p d r := by
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hcard, hs⟩ := ih
    let b := a + m*p
    let t := (Finset.range p).filter fun x => SafePair p d (b+x)
    let u := t.image (fun x => b+x)
    have hu : ∀ r ∈ u, b ≤ r ∧ r < b+p ∧ SafePair p d r := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hrange, hsafe⟩ := Finset.mem_filter.mp hx
      exact ⟨Nat.le_add_right b x, Nat.add_lt_add_left (Finset.mem_range.mp hrange) b, hsafe⟩
    have disj : Disjoint s u := by
      apply Finset.disjoint_left.mpr
      intro r hr hr'
      exact (Nat.not_lt_of_ge (hu r hr').1) (hs r hr).2.1
    have hcount : p ≤ u.card + 27*(d+1) := by
      have hi : Function.Injective (fun x : ℕ => b+x) := fun _ _ e => Nat.add_left_cancel e
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range p)
        (fun x => SafePair p d (b+x))
      rw [Finset.card_range] at hpart
      unfold u
      rw [Finset.card_image_of_injective _ hi]
      exact hpart.symm.le.trans (Nat.add_le_add_left (badBases hp gt d b) _)
    refine ⟨s ∪ u, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint disj, Nat.succ_mul, Nat.succ_mul]
      omega
    · intro r hr
      rw [Nat.succ_mul]
      rcases Finset.mem_union.mp hr with h | h
      · obtain ⟨l, v, q⟩ := hs r h
        exact ⟨l, by omega, q⟩
      · obtain ⟨l, v, q⟩ := hu r h
        exact ⟨by omega, by omega, q⟩

/-- Reserve the required right margin, discard the final incomplete block and exclude
the exceptional adjacent pairs. Each of these losses costs at most half a percent. -/
theorem safeCount {p j d n : ℕ} (hp : p.Prime) (big : 8192*(d+1) < p) (hj : 0 < j)
    (wide : p^(j+2) ≤ n) (a : ℕ) :
    ∃ s : Finset ℕ, 65*n ≤ 66*s.card ∧
      ∀ r ∈ s, a ≤ r ∧ r + 2*p^j*(d*p) < a+n ∧ SafePair p d r := by
  let L := 2*p^j*(d*p)
  let m := (n-L)/p
  rw [Nat.pow_add, Nat.pow_two] at wide
  have margin : 200*L ≤ n := by
    calc
      200*L = p^j*((400*d)*p) := by
        unfold L
        rw [show (400 : ℕ) = 200*2 by decide]
        ac_rfl
      _ ≤ p^j*(p*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p (by omega))
      _ ≤ n := wide
  have remBound : 200*p ≤ n := by
    have hpow := Nat.le_self_pow (Nat.ne_of_gt hj) p
    exact (Nat.mul_le_mul (show 200 ≤ p^j by omega)
      (Nat.le_mul_of_pos_right p hp.pos)).trans wide
  have fit : m*p ≤ n-L := Nat.div_mul_le_self _ _
  have rem : n-L < m*p+p := Nat.lt_div_mul_add hp.pos
  have bad : 200*(m*(27*(d+1))) ≤ n := by
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left m (show 200*(27*(d+1)) ≤ p by omega)).trans
      (fit.trans (Nat.sub_le n L))
  obtain ⟨s, hcount, hs⟩ := safeBlocks hp (by omega) d a m
  refine ⟨s, by omega, ?_⟩
  intro r hr
  obtain ⟨l, h, q⟩ := hs r hr
  exact ⟨l, show r + L < a+n by omega, q⟩

#print axioms safeCount

end BCert.Box
