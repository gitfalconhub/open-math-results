import BlockRoots

/-!
# Density of safe blocks with a reserved right margin

We apply the complete-period count in BlockRoots with the loss accounting of
WideCount, reserving L extra places so that all shifts stay inside the interval.
-/

namespace BCert.Box

open scoped Classical

/-- Count the safe translated residues on consecutive complete blocks of length p. -/
private theorem completeBlocks {p L H : ℕ} (hp : p.Prime) (small : L ≤ p) (gt : H < p)
    (d a m : ℕ) :
    ∃ s : Finset ℕ, m*p ≤ s.card + m*blockLimit d L H ∧
      ∀ r ∈ s, a ≤ r ∧ r < a + m*p ∧ SafeBlock p d r L H := by
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hcard, hs⟩ := ih
    let b := a + m*p
    let t := (Finset.range p).filter fun x => SafeBlock p d (b+x) L H
    let u := t.image (fun x => b+x)
    have hu : ∀ r ∈ u, b ≤ r ∧ r < b+p ∧ SafeBlock p d r L H := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hrange, hsafe⟩ := Finset.mem_filter.mp hx
      exact ⟨Nat.le_add_right b x, Nat.add_lt_add_left (Finset.mem_range.mp hrange) b, hsafe⟩
    have disj : Disjoint s u := by
      apply Finset.disjoint_left.mpr
      intro r hr hr'
      exact (Nat.not_lt_of_ge (hu r hr').1) (hs r hr).2.1
    have hcount : p ≤ u.card + blockLimit d L H := by
      have hi : Function.Injective (fun x : ℕ => b+x) := fun _ _ e => Nat.add_left_cancel e
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range p)
        (fun x => SafeBlock p d (b+x) L H)
      rw [Finset.card_range] at hpart
      unfold u
      rw [Finset.card_image_of_injective _ hi]
      exact hpart.symm.le.trans (Nat.add_le_add_left (blockRoots hp small gt d b) _)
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

/-- Account once for the displacement, the block length, the final partial period,
and the exceptional starting indices in the complete periods. -/
private theorem countAfterLosses {A M L p m W n c : ℕ} (hA : 0 < A)
    (margin : 8*A*M ≤ n) (length : 8*A*L ≤ n) (last : 8*A*p ≤ n)
    (bad : 8*A*(m*W) ≤ n) (rem : n-(M+L) < m*p+p) (count : m*p ≤ c + m*W) :
    A*n ≤ (A+1)*c := by
  have total : 4*((A+1)*(M+L+p+m*W)) ≤ n+n+n+n := by
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_right _ (show 4*(A+1) ≤ 8*A by omega)).trans
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add margin length) last) bad
  have cover : n ≤ c+(M+L+p+m*W) := by omega
  have scaled := Nat.mul_le_mul_left (A+1) cover
  rw [Nat.mul_add, Nat.succ_mul A n] at scaled
  omega

/-- At sufficiently large primes, safe starts of the entire block retain density
at least A/(A+1), uniformly in the location of the interval. -/
theorem blockCount (d L H A : ℕ) (hA : 0 < A) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → B < p → 0 < j → p^(j+2) ≤ n →
      ∀ a : ℕ, ∃ s : Finset ℕ, A*n ≤ (A+1)*s.card ∧
        ∀ r ∈ s, a ≤ r ∧ r+2*p^j*(d*p)+L ≤ a+n ∧ SafeBlock p d r L H := by
  refine ⟨L + H + 8*A + 8*A*2*d + 8*A*blockLimit d L H, ?_⟩
  intro p j n hp big hj wide a
  let M := 2*p^j*(d*p)
  let m := (n-(M+L))/p
  rw [Nat.pow_add, Nat.pow_two] at wide
  have small : L ≤ p := by omega
  have margin : 8*A*M ≤ n := by
    calc
      8*A*M = p^j*((8*A*2*d)*p) := by unfold M; ac_rfl
      _ ≤ p^j*(p*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p (by omega))
      _ ≤ n := wide
  have last : 8*A*p ≤ n := by
    have hpow := Nat.le_self_pow (Nat.ne_of_gt hj) p
    exact (Nat.mul_le_mul (show 8*A ≤ p^j by omega)
      (Nat.le_mul_of_pos_right p hp.pos)).trans wide
  have length : 8*A*L ≤ n := (Nat.mul_le_mul_left _ small).trans last
  have fit : m*p ≤ n-(M+L) := Nat.div_mul_le_self _ _
  have rem : n-(M+L) < m*p+p := Nat.lt_div_mul_add hp.pos
  have bad : 8*A*(m*blockLimit d L H) ≤ n := by
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left m (show 8*A*blockLimit d L H ≤ p by omega)).trans
      (fit.trans (Nat.sub_le n (M+L)))
  obtain ⟨s, hcount, hs⟩ := completeBlocks hp small (by omega : H < p) d a m
  refine ⟨s, countAfterLosses hA margin length last bad rem hcount, ?_⟩
  intro r hr
  obtain ⟨l, h, q⟩ := hs r hr
  exact ⟨l, show r+M+L ≤ a+n by omega, q⟩

#print axioms blockCount

end BCert.Box

