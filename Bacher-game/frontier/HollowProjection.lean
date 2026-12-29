import IsolatedEdges
import HollowSum

/-! Isolated zeros in an interval can be counted by their centers.
An event at one projected slot can account for at most two centers. -/
namespace BCert.Row12.LeftCertificate
open Travel BCert.Row12.Warm Early Progression Ends
open BCert.Window BCert.Window.Intervals Finset
open scoped Classical
variable {L : Set Pos} {k a n r c u : ℕ}

noncomputable def centers (v : Word) (a n : ℕ) : Finset ℕ :=
  (Ico a (a+n)).filter fun c => a < c ∧ Hollow v c

theorem center_count (v : Word) (a n : ℕ) : (centers v a n).card = holes v a n := by
  induction n with
  | zero => simp [centers,holes,Window.total]
  | succ n ih =>
    have b : holes v a (n+1) = holes v a n + isolated v a (a+n) := rfl
    have h : Ico a (a+(n+1)) = insert (a+n) (Ico a (a+n)) := by
      ext x
      simp only [mem_Ico,mem_insert]
      omega
    have ne : a+n ∉ centers v a n := by simp [centers]
    have q : isolated v a (a+n) = if a < a+n ∧ Hollow v (a+n) then 1 else 0 := by
      unfold isolated
      split <;> split <;> first | rfl | (simp only [previous,Hollow] at *;tauto)
    rw [b,q]
    unfold centers
    rw [h,filter_insert]
    change (if a<a+n ∧ Hollow v (a+n) then insert (a+n) (centers v a n)
      else centers v a n).card = _
    split <;> simp [ne,ih]

theorem center_gap {v : Word} {b : ℕ}
    (p : c ∈ centers v a n) (q : b ∈ centers v a n) (ne : c ≠ b) :
    c+2 ≤ b ∨ b+2 ≤ c := by
  have x := (mem_filter.mp p).2.2
  have y := (mem_filter.mp q).2.2
  have h : b ≠ c+1 := fun t => y.2.1 (t.symm ▸ x.2.2)
  have g : c ≠ b+1 := fun t => x.2.1 (t.symm ▸ y.2.2)
  omega

/-- u records which line is used after forgetting the time.
The time and site here need not be the last creation of any center. -/
def occupied (L : Set Pos) (k u : ℕ) : Prop :=
  ∃ t r s, 1 ≤ t ∧ t < horizon k ∧ r ≤ u ∧ u ≤ r+1 ∧
    event (Travel.sample L k) t r ∧ Mark L k t r ∧
    s+5=slot k (t+1) u ∧ OnLine L k s

noncomputable def slots (L : Set Pos) (k a n : ℕ) :=
  (Icc a (a+n+1)).filter (occupied L k)

noncomputable def added (L : Set Pos) (k a n : ℕ) :=
  centers (Probe L 1 k) a n \ centers (Travel.sample L k 1) a n

theorem project (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a)
    (fit : a+n+horizon k ≤ k) (h : c ∈ added L k a n) :
    ∃ u ∈ slots L k a n, c ≤ u+1 ∧ u ≤ c+2 := by
  obtain ⟨x,y⟩ := mem_sdiff.mp h
  obtain ⟨range,lo,final⟩ := mem_filter.mp x
  have up := (mem_Ico.mp range).2
  have ini : ¬Hollow (Travel.sample L k 1) c :=
    fun z => y (mem_filter.mpr ⟨range,lo,z⟩)
  obtain ⟨t,r,tr⟩ := latest law hk (by omega) (by omega) ini final
  obtain ⟨u,s,z⟩ := tr.witness hk
  have b := z.location
  exact ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
    t,r,s,tr.pos,tr.time,z.lower,z.upper,tr.move,tr.paid,z.number,z.real⟩,b⟩

#print axioms center_count
#print axioms center_gap
#print axioms project

end BCert.Row12.LeftCertificate
