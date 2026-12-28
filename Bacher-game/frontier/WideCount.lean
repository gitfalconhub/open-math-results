import WideBases

namespace BCert.Box

open scoped Classical

/-- Count the safe translated residues on consecutive complete blocks of length p. -/
private theorem wideBlocks {p H : ℕ} (hp : p.Prime) (gt : H+1 < p) (d a m : ℕ) :
    ∃ s : Finset ℕ, m*p ≤ s.card + m*wideLimit d H ∧
      ∀ r ∈ s, a ≤ r ∧ r < a + m*p ∧ SafeRange p d r H := by
  induction m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨s, hcard, hs⟩ := ih
    let b := a + m*p
    let t := (Finset.range p).filter fun x => SafeRange p d (b+x) H
    let u := t.image (fun x => b+x)
    have hu : ∀ r ∈ u, b ≤ r ∧ r < b+p ∧ SafeRange p d r H := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hrange, hsafe⟩ := Finset.mem_filter.mp hx
      exact ⟨Nat.le_add_right b x, Nat.add_lt_add_left (Finset.mem_range.mp hrange) b, hsafe⟩
    have disj : Disjoint s u := by
      apply Finset.disjoint_left.mpr
      intro r hr hr'
      exact (Nat.not_lt_of_ge (hu r hr').1) (hs r hr).2.1
    have hcount : p ≤ u.card + wideLimit d H := by
      have hi : Function.Injective (fun x : ℕ => b+x) := fun _ _ e => Nat.add_left_cancel e
      have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range p)
        (fun x => SafeRange p d (b+x) H)
      rw [Finset.card_range] at hpart
      unfold u
      rw [Finset.card_image_of_injective _ hi]
      exact hpart.symm.le.trans (Nat.add_le_add_left (wideBases hp gt d b) _)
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

/-- Each of three losses is small enough to pay for a third of the total allowance. -/
private theorem combineLosses {A L p m W n c : ℕ} (hA : 0 < A)
    (margin : 6*A*L ≤ n) (last : 6*A*p ≤ n) (bad : 6*A*(m*W) ≤ n)
    (rem : n-L < m*p+p) (count : m*p ≤ c + m*W) : A*n ≤ (A+1)*c := by
  have total : 3*((A+1)*(L+p+m*W)) ≤ n+n+n := by
    rw [← Nat.mul_assoc]
    apply (Nat.mul_le_mul_right _ (show 3*(A+1) ≤ 6*A by omega)).trans
    rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add (Nat.add_le_add margin last) bad
  have cover : n ≤ c+(L+p+m*W) := by omega
  have scaled := Nat.mul_le_mul_left (A+1) cover
  rw [Nat.mul_add, Nat.succ_mul A n] at scaled
  omega

/-- Uniformly in the interval location, retain density A/(A+1) while reserving
the right margin and avoiding all small adjacent-power relations. -/
theorem wideCount (d H A : ℕ) (hA : 0 < A) :
    ∃ B : ℕ, ∀ {p j n : ℕ}, p.Prime → B < p → 0 < j → p^(j+2) ≤ n →
      ∀ a : ℕ, ∃ s : Finset ℕ, A*n ≤ (A+1)*s.card ∧
        ∀ r ∈ s, a ≤ r ∧ r+2*p^j*(d*p) < a+n ∧ SafeRange p d r H := by
  refine ⟨H+1 + 6*A + 6*A*2*d + 6*A*wideLimit d H, ?_⟩
  intro p j n hp big hj wide a
  let L := 2*p^j*(d*p)
  let m := (n-L)/p
  rw [Nat.pow_add, Nat.pow_two] at wide
  have margin : 6*A*L ≤ n := by
    calc
      6*A*L = p^j*((6*A*2*d)*p) := by unfold L; ac_rfl
      _ ≤ p^j*(p*p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right p (by omega))
      _ ≤ n := wide
  have last : 6*A*p ≤ n := by
    have hpow := Nat.le_self_pow (Nat.ne_of_gt hj) p
    exact (Nat.mul_le_mul (show 6*A ≤ p^j by omega)
      (Nat.le_mul_of_pos_right p hp.pos)).trans wide
  have fit : m*p ≤ n-L := Nat.div_mul_le_self _ _
  have rem : n-L < m*p+p := Nat.lt_div_mul_add hp.pos
  have bad : 6*A*(m*wideLimit d H) ≤ n := by
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left m (show 6*A*wideLimit d H ≤ p by omega)).trans
      (fit.trans (Nat.sub_le n L))
  obtain ⟨s, hcount, hs⟩ := wideBlocks hp (by omega : H+1 < p) d a m
  refine ⟨s, combineLosses hA margin last bad rem hcount, ?_⟩
  intro r hr
  obtain ⟨l, h, q⟩ := hs r hr
  exact ⟨l, show r + L < a+n by omega, q⟩

#print axioms wideCount

end BCert.Box

