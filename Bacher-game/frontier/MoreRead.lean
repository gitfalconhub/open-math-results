import MoreInputs

/-! Count an occupied four-edge interval once. A second isolated
rise in its interior gives four changes. -/
namespace BCert.Row12.Neighbors.Six.Extra.More
open Window Counterflow Horizon Powers
variable {L : Set Pos} {k a r N t j b : ℕ}

noncomputable abbrev cost (L : Set Pos) (k t a : ℕ) := changes (Travel.sample L k t) a 4

private theorem late (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+4≤N) (md : a%4=3) (ht : k/3≤t) : 2≤cost L k t a := by
  apply Pay.slot tr law lo fit md (by omega) (by decide : 1≤4)
  rcases ht.eq_or_lt with eq|gt
  · subst t
    exact tr.highBit law (by omega) (by omega) (by omega)
  have big := tr.high
  rw [future law (by omega) (by omega)]
  exact (tr.below _ (by omega) (by omega)).mpr (by omega)

private theorem single (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+4≤N) (md : a%4=3) (loc : j≤4)
    (lit : Pay.u L k (a+j)) : 2≤cost L k (k/3-1) a :=
  Pay.slot tr law lo fit md le_rfl loc lit

private theorem twice (tr : Tracks L k N) (law : IsPSet L) (lo : 19≤a)
    (fit : a+4≤N) (md : a%4=3)
    (lit : Pay.u L k (a+1) ∧ ¬ Pay.u L k (a+2) ∧ Pay.u L k (a+3)) :
    4≤cost L k (k/3-1) a := by
  have first := Pay.raise (n:=2) (tr.stableOdd law lo (by omega) md le_rfl)
    lit.2.1 (by decide : 1≤2) lit.1
  have last := Pay.raise (n:=2) lit.2.1
    (tr.stableOdd law (by omega) fit (by omega) le_rfl) (by decide : 1≤2) lit.2.2
  exact Pay.glue first last

theorem mark79 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+24) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact (late tr law (by omega) (by omega) (by omega) done)
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+28-12) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := More79.localStep _ ok
    (inputs79 law tr cx shape (by omega : (a+28)%120=79) (by omega))
  rcases g with p|p
  · refine (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4) ?_)
    rw [show a+24+1=a+28-12+9 by omega]
    exact (beforePrior L k (a+28-12) 9).mp p
  · refine (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_)
    rw [show a+24+3=a+28-12+11 by omega]
    exact (beforePrior L k (a+28-12) 11).mp p

theorem mark87 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+20) ∨ 2≤cost L k t (a+32) ∨ 4≤cost L k t (a+28) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact (.inl (late tr law (by omega) (by omega) (by omega) done))
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+36-17) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := More87.localStep _ ok
    (inputs87 law tr cx shape (by omega : (a+36)%120=87) (by omega))
  rcases g with p|p|p
  · refine (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_))
    rw [show a+20+3=a+36-17+4 by omega]
    exact (beforePrior L k (a+36-17) 4).mp p
  · refine (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_)))
    rw [show a+32+3=a+36-17+16 by omega]
    exact (beforePrior L k (a+36-17) 16).mp p
  · refine (.inr (.inr (twice tr law (by omega) (by omega) (by omega) ?_)))
    rw [show a+28+1=a+36-17+10 by omega, show a+28+2=a+36-17+11 by omega,
      show a+28+3=a+36-17+12 by omega]
    exact ⟨(beforePrior L k (a+36-17) 10).mp p.1,fun v => p.2.1 ((beforePrior L k (a+36-17) 11).mpr v),
      (beforePrior L k (a+36-17) 12).mp p.2.2⟩

theorem mark107 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+36) ∨ 2≤cost L k t (a+44) ∨ 2≤cost L k t (a+52) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact (.inr (.inl (late tr law (by omega) (by omega) (by omega) done)))
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+56-18) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := More107.localStep _ ok
    (inputs107 law tr cx shape (by omega : (a+56)%120=107) (by omega))
  rcases g with p|p|p|p|p
  · refine (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_))
    rw [show a+36+3=a+56-18+1 by omega]
    exact (beforePrior L k (a+56-18) 1).mp p
  · refine (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4) ?_)))
    rw [show a+44+1=a+56-18+7 by omega]
    exact (beforePrior L k (a+56-18) 7).mp p
  · refine (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 2≤4) ?_)))
    rw [show a+44+2=a+56-18+8 by omega]
    exact (beforePrior L k (a+56-18) 8).mp p
  · refine (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_)))
    rw [show a+44+3=a+56-18+9 by omega]
    exact (beforePrior L k (a+56-18) 9).mp p
  · refine (.inr (.inr (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4) ?_)))
    rw [show a+52+1=a+56-18+15 by omega]
    exact (beforePrior L k (a+56-18) 15).mp p

theorem mark111 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+36) ∨ 2≤cost L k t (a+44) ∨ 2≤cost L k t (a+56) ∨ 4≤cost L k t (a+52) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact (.inr (.inl (late tr law (by omega) (by omega) (by omega) done)))
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+60-15) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := More111.localStep _ ok
    (inputs111 law tr cx shape (by omega : (a+60)%120=111) (by omega))
  rcases g with p|p|p|p|p|p|p
  · refine (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_))
    apply (beforePrior L k (a+36+3) 0).mp
    simp only [Counterflow.read,excerpt,col] at p ⊢
    rw [show (fastTime k-1-3)*(2*k)+2*(a+36+3+1)+(22+2*0)-24 =
      (fastTime k-1-3)*(2*k)+2*(a+60-15+1)+10-24 by omega]
    exact p
  · refine (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4) ?_)))
    rw [show a+44+1=a+60-15+0 by omega]
    exact (beforePrior L k (a+60-15) 0).mp p
  · refine (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 2≤4) ?_)))
    rw [show a+44+2=a+60-15+1 by omega]
    exact (beforePrior L k (a+60-15) 1).mp p
  · refine (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_)))
    rw [show a+44+3=a+60-15+2 by omega]
    exact (beforePrior L k (a+60-15) 2).mp p
  · refine (.inr (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4) ?_))))
    rw [show a+56+1=a+60-15+12 by omega]
    exact (beforePrior L k (a+60-15) 12).mp p
  · refine (.inr (.inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4) ?_))))
    rw [show a+56+3=a+60-15+14 by omega]
    exact (beforePrior L k (a+60-15) 14).mp p
  · refine (.inr (.inr (.inr (twice tr law (by omega) (by omega) (by omega) ?_))))
    rw [show a+52+1=a+60-15+8 by omega, show a+52+2=a+60-15+9 by omega,
      show a+52+3=a+60-15+10 by omega]
    exact ⟨(beforePrior L k (a+60-15) 8).mp p.1,fun v => p.2.1 ((beforePrior L k (a+60-15) 9).mpr v),
      (beforePrior L k (a+60-15) 10).mp p.2.2⟩

#print axioms mark79
#print axioms mark87
#print axioms mark107
#print axioms mark111
end BCert.Row12.Neighbors.Six.Extra.More
