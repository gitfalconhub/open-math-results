import BitScanDemand

namespace BCert.BitScan
open Second Classical Window Row12 Row12.Warm Row12.Neighbors Row12.Neighbors.Six.Extra
noncomputable section
variable {p : Field} {L : Set Pos} {k N a T b n r : ℕ}

theorem oppOpp (x : Tag) : opp (opp x) = x := by
  cases x
  simp [opp]

/-- This is completeness only for the signed demands.
    A realization need not be a game row. -/
theorem consistent (p : Field) (k N : ℕ) :
    ¬conflict p k N ↔ ∃ v : Word, ∀ x, required p k N x → read v x := by
  constructor
  · intro no
    refine ⟨fun j => required p k N (atom j),?_⟩
    rintro ⟨root,flip⟩ h
    cases root with
    | zero =>
      cases flip
      · exact (no ⟨zero,h,Or.inl rfl⟩).elim
      exact (oppEq _ zero).mpr (zeroOff _)
    | succ j =>
      cases flip
      · exact (atomEq _ j).mpr h
      exact (oppEq _ (atom j)).mpr (fun v => no ⟨atom j,(atomEq _ j).mp v,h⟩)
  rintro ⟨v,real⟩ ⟨x,h,g⟩
  exact (oppEq v x).mp (real _ g) (real _ h)

/-- Select any subset of demands, so finite witnesses suffice. -/
def enforce (need : Tag → Prop) (x : Tag) : Tag :=
  if need x then opp zero else if need (opp x) then zero else x

theorem preserve {v : Word} {need : Tag → Prop} (sound : ∀ x, need x → read v x) (x : Tag) :
    read v (enforce need x) ↔ read v x := by
  unfold enforce
  split
  · rename_i h
    exact iff_of_true ((oppEq _ _).mpr (zeroOff _)) (sound _ h)
  split
  · rename_i h
    exact iff_of_false (zeroOff v) ((oppEq v x).mp (sound _ h))
  exact Iff.rfl

def constrained (p : Field) (k T b : ℕ) (need : Tag → Prop) (a : ℕ) :=
  enforce need (site p k T b a)

theorem constrainedBound (law : IsPSet L) (tr : Tracks L k N)
    {need : Tag → Prop} (subset : ∀ x, need x → required (field L) k N x)
    (cert : Scan (constrained (field L) k T b need) a (a+n) r) :
    changes (Travel.sample L k T) a n + r ≤ n := by
  apply upper _ cert.isSaved
  refine ⟨E L (2*k),fun s => ?_⟩
  exact (preserve (fun x q => requiredOn law tr (subset x q)) _).trans (reads law k T b s)

/-- If a scan of just one twenty-edge interval saves thirteen edges
    after enforcing mandatory signs, it contradicts the failure hypothesis
    on that row. -/
theorem limited (law : IsPSet L) (h : Aligned L k N)
    (fit : a+96≤N) (md : a%120=51) (late : k/3-1≤T)
    {need : Tag → Prop} (subset : ∀ x, need x → required (field L) k N x)
    (cert : Scan (constrained (field L) k T b need) a (a+20) r ∨
      Scan (constrained (field L) k T b need) (a+20) (a+20+20) r) :
    r≤12 := by
  rcases cert with z|z
  · have v := constrainedBound law h.tracks subset z
    have u := h.firstEight law fit md late
    omega
  have v := constrainedBound law h.tracks subset z
  have u := h.nextEight law fit md late
  omega

#print axioms consistent
#print axioms preserve
#print axioms constrainedBound
#print axioms limited
end
end BCert.BitScan
