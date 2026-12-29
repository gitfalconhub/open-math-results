import PinGame

/-!
A band has two final descending pairs. One of them has to spend a key on
the preceding physical row, either at time zero or on its last creation.
All physical heaps assigned to separated bands are distinct.
-/
namespace BCert.Row12.Falling
open Early Progression Ends
open BCert.Row12.LeftCertificate.Pin
variable {L : Set Pos} {k r a b c v j : ℕ}

/-- Time zero includes descent throughout the sampled history from time one. -/
def latestEdge (L : Set Pos) (k a j : ℕ) :=
  (j = 0 ∨ ¬edge (Travel.sample L k j) a) ∧
    ∀ t, j < t → t ≤ horizon k → edge (Travel.sample L k t) a

/-- All four cells of the key band, with the precise drop being paid for.
The leftmost cell r−1 can be charged only at a positive time. -/
def placed (L : Set Pos) (k r b : ℕ) :=
  ∃ j v, j < horizon k ∧ r-1 ≤ v ∧ v ≤ r+2 ∧ v+1 < k ∧
    key L k j v ∧ witness L k j v b ∧ (j = 0 → r ≤ v) ∧
    ∃ a, (a=r ∨ a=r+2) ∧ v ≤ a ∧ a ≤ v+1 ∧ latestEdge L k a j

theorem placed.real (p : placed L k r b) : live L k b := by
  obtain ⟨_,_,_,_,_,_,_,w,_⟩ := p
  exact w.real

theorem placed.separated (p : placed L k r b) (q : placed L k a c) (sep : r+4≤a) :
    b ≠ c := by
  rintro rfl
  obtain ⟨_,_,_,_,x,u,_,w,_⟩ := p
  obtain ⟨_,_,_,y,_,v,_,z,_⟩ := q
  have := (w.unique z u v).2
  omega

/-- A crossed mixed bit alone suffices. -/
theorem mixed_band (law : IsPSet L) (hr : 2≤r)
    (big : (2*r+20)^2 ≤ 2*(k+1))
    (pin : LeftCertificate.Pin.mixed L (2*(k+1)) r 4 4)
    (last : repeated (Travel.sample L k (horizon k)) r 2) :
    ∃ b, placed L k r b := by
  have sp := room (show LeftCertificate.Pin.Window (2*(k+1)) r from ⟨hr,big,by omega⟩)
  have stop : 1≤horizon k := by unfold horizon;omega
  by_cases miss : ∃ i<2, ∃ t, 1 ≤ t ∧ t ≤ horizon k ∧
      ¬edge (Travel.sample L k t) (r+2*i)
  · obtain ⟨i,hi,t,lo,up,h⟩ := miss
    obtain ⟨j,v,jl,ju,x,y,p,n,w⟩ := from_new law (by omega) lo up
      (by omega) (by omega) (last i hi) h
    obtain ⟨b,z⟩ := attach law (by omega) (by omega) p
    exact ⟨b,j,v,ju,by omega,by omega,by omega,p,z,by omega,
      r+2*i,by omega,x,y,.inr n,w⟩
  have every (t : ℕ) (lo : 1≤t) (up : t≤horizon k) :
      repeated (Travel.sample L k t) r 2 :=
    fun i h => Classical.byContradiction fun x => miss ⟨i,h,t,lo,up,x⟩
  obtain ⟨v,lo,up,p⟩ := first_key law hr big pin (every 1 le_rfl stop)
  obtain ⟨b,z⟩ := attach_zero law hr big lo up p
  refine ⟨b,0,v,stop,by omega,up,by omega,p,z,fun _ => lo,?_⟩
  by_cases h : v=r
  · exact ⟨r,.inl rfl,by omega,by omega,.inl rfl,fun t l u => every t l u 0 (by decide)⟩
  exact ⟨r+2,.inr rfl,up,by omega,.inl rfl,fun t l u => every t l u 1 (by decide)⟩

/-- Only one alignment condition and one probe in a smaller row are needed.
The statement has no hypothesis on the first sample. -/
theorem pin_band (law : IsPSet L) (hr : 2≤r)
    (big : (2*r+20)^2 ≤ 2*(k+1)) (dv : 2*(r+2) ∣ k+1)
    (hit : Probe L 1 (r+2) r)
    (last : repeated (Travel.sample L k (horizon k)) r 2) :
    ∃ b, placed L k r b := by
  exact mixed_band law hr big (aligned_pin law hr big dv hit) last

theorem pin_final (law : IsPSet L) (hr : 2≤r)
    (big : (2*r+20)^2 ≤ 2*(k+1)) (dv : 2*(r+2) ∣ k+1)
    (hit : Probe L 1 (r+2) r)
    (last : repeated (Probe L 1 k) r 2) : ∃ b, placed L k r b := by
  have sp := room (show LeftCertificate.Pin.Window (2*(k+1)) r from ⟨hr,big,by omega⟩)
  apply pin_band law hr big dv hit
  intro i hi
  rw [edge,quick law (by omega) (by omega),quick law (by omega) (by omega)]
  exact last i hi

#print axioms placed.real
#print axioms placed.separated
#print axioms mixed_band
#print axioms pin_band
#print axioms pin_final
end BCert.Row12.Falling
