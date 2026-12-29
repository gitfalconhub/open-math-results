import HollowProjection

/-! A bound on arbitrary initial subintervals in terms of the first
sample and the number of distinct slots occupied at least once.
The corrections for vanished isolated zeros and long runs are kept. -/
namespace BCert.Row12.LeftCertificate
open Travel BCert.Row12.Warm Early Progression Ends
open BCert.Window BCert.Window.Intervals Finset
open scoped Classical
variable {L : Set Pos} {k a n r c u : ℕ}

noncomputable def gone (L : Set Pos) (k a n : ℕ) :=
  centers (Travel.sample L k 1) a n \ centers (Probe L 1 k) a n

theorem projected_count (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a)
    (fit : a+n+horizon k ≤ k) :
    (added L k a n).card ≤ 2 * (slots L k a n).card := by
  let p (x : ℕ) := if h : x ∈ added L k a n then
    Classical.choose (project law hk ha fit h) else 0
  have loc (x : ℕ) (h : x ∈ added L k a n) :
      p x ∈ slots L k a n ∧ x ≤ p x+1 ∧ p x ≤ x+2 := by
    unfold p
    rw [dif_pos h]
    exact Classical.choose_spec (project law hk ha fit h)
  have cap : (added L k a n).card ≤ ((range 2) ×ˢ slots L k a n).card := by
    apply card_le_card_of_injOn (fun x => (if x < p x then 0 else 1,p x))
    · intro x h
      exact mem_product.mpr ⟨mem_range.mpr (by change (if x < p x then 0 else 1) < 2;split <;> omega),(loc x h).1⟩
    intro x hx y hy eq
    obtain ⟨side,place⟩ := Prod.mk.inj eq
    have l := (loc x hx).2
    have r := (loc y hy).2
    by_contra diff
    have g := center_gap (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 diff
    split_ifs at side <;> omega
  simpa only [card_product,card_range] using cap

private theorem balance_sets (v w : Finset ℕ) :
    v.card + (w \ v).card = w.card + (v \ w).card := by
  have h (x y : Finset ℕ) : (x \ y).card + (x ∩ y).card = x.card := by
    have d := card_sdiff_add_card_eq_card (inter_subset_left (s₁:=x) (s₂:=y))
    have e : x \ (x ∩ y) = x \ y := by
      ext t
      simp only [mem_sdiff,mem_inter]
      tauto
    rwa [e] at d
  have e := h v w
  have f := h w v
  rw [inter_comm w v] at f
  omega

theorem signed_bound (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a)
    (fit : a+n+horizon k ≤ k) :
    3*changes (Probe L 1 k) a n +
        2*flats (Probe L 1 k) a n + 2*(gone L k a n).card ≤
      2*n + 2*holes (Travel.sample L k 1) a n + 4*(slots L k a n).card + 2 := by
  have h := estimate (Probe L 1 k) a n
  have e := balance_sets (centers (Probe L 1 k) a n)
    (centers (Travel.sample L k 1) a n)
  rw [center_count,center_count] at e
  have q := projected_count law hk ha fit
  unfold added at q
  unfold gone
  omega

#print axioms projected_count
#print axioms signed_bound

end BCert.Row12.LeftCertificate
