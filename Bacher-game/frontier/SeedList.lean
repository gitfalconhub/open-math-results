import SeedBase
namespace BCert.RaySeed
open PairWindow RaySymbolic

variable {L : Set BCert.Pos} {k b : ℕ}

private theorem empty_diagonal (law : BCert.IsPSet L) (hk : 0<k) : ¬Site L k k :=
  fun h => PairWindow.diag law _ hk ((site_pos law hk hk).mp h)

/-- A full interval avoids the diagonal. For even k it must begin at 0,
    and for odd k>1 it must end at 0. -/
theorem interval_flat (law : BCert.IsPSet L) (hk : 0<k) (h : Interval L k) :
    Flat L k := by
  obtain ⟨c,hc,all⟩ := h
  intro n hn nk
  by_cases zero : c=0
  · subst c
    have s (x : ℕ) (px : 0<x) (xk : x<k) : pair k x ∈ L := by
      apply (site_pos law hk px).mp
      simpa using all x xk
    exact iff_of_true (s n hn nk) ((one law hk).mp (s 1 (by decide) (by omega)))
  have gt : k<c := by
    by_contra bad
    have q := all (k-c) (by omega)
    rw [show c+(k-c)=k by omega] at q
    exact empty_diagonal law hk q
  have odd : k%2≠0 := by
    have q := all (2*k-1-c) (by omega)
    rw [show c+(2*k-1-c)=k-1+k by omega,site_flip law hk,
      site_pos law hk (by omega),almost law (by omega)] at q
    exact q
  have start : c=k+1 := by
    by_contra bad
    have q := all (2*k+1-c) (by omega)
    rw [show c+(2*k+1-c)=1+2*k by omega,site_clock law hk,
      site_pos law hk (by decide),one law hk] at q
    exact odd q
  have q := all (n-1) (by omega)
  rw [show c+(n-1)=n+k by omega,site_flip law hk,site_pos law hk hn] at q
  exact iff_of_false q odd

theorem flat_interval (law : BCert.IsPSet L) (hk : 0<k) (h : Flat L k) :
    Interval L k := by
  by_cases even : k%2=0
  · refine ⟨0,by omega,fun j hj => ?_⟩
    rw [Nat.zero_add]
    by_cases z : j=0
    · subst j; exact site_zero law hk
    exact (site_pos law hk (by omega : 0<j)).mpr ((h j (by omega) hj).mpr even)
  by_cases e : k=1
  · refine ⟨0,by omega,fun j hj => ?_⟩
    rw [show 0+j=0 by omega]
    exact site_zero law hk
  refine ⟨k+1,by omega,fun j hj => ?_⟩
  rw [show k+1+j=j+1+k by omega,site_flip law hk]
  by_cases f : j+1=k
  · rw [f];exact empty_diagonal law hk
  rw [site_pos law hk (by omega),h _ (by omega) (by omega)]
  exact even

/-- Exact scope of the b=1 starting condition. This classifies when the
    segment induction starts. It imposes no condition on unrelated seeds. -/
theorem exact_list (law : BCert.IsPSet L) (hk : 0<k) :
    HasSegment L k 1 ↔ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=7 := by
  change HasSegment L k 1 ↔ Listed k
  rw [seed_interval law hk,show Interval L k ↔ Flat L k from
    ⟨interval_flat law hk,flat_interval law hk⟩,flat_iff law hk]

/-- Unconditional game-level application for all five supported anchors. -/
theorem all_rows (law : BCert.IsPSet L) (h : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=7)
    (ray : b%(2*k)=1) : HasSegment L k b :=
  along law (by omega) ((exact_list law (by omega)).mpr h) ray

#print axioms exact_list
#print axioms all_rows
end BCert.RaySeed
