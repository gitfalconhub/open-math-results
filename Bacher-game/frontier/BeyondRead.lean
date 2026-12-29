import BeyondInputs

/-! Count an occupied four-edge interval once. A second isolated
rise in its interior gives four changes. -/
namespace BCert.Row12.Neighbors.Six.Extra.Beyond
open Window Counterflow Horizon Powers More
variable {L : Set Pos} {k a r N t j b : ℕ}

private theorem atSite (L : Set Pos) (k b z s : ℕ) (eq : 2*(b+1)+z=24+2*s) :
    (read L k b).E 0 3 z ↔ Pay.u L k s := by
  simp only [Counterflow.read,excerpt,col,Nat.sub_zero,Pay.u,Travel.sample,Travel.slot]
  rw [show fastTime k-1-3=2*(k/3-1) by unfold fastTime;omega,Nat.mul_comm (2*(k/3-1))]
  rw [show 2*k*(2*(k/3-1))+2*(b+1)+z-24 = 2*k*(2*(k/3-1))+2*s by omega]
  rfl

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

theorem mark63 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+8) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact late tr law (by omega) (by omega) (by omega) done
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+0) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have p := Beyond63.localStep _ ok
    (inputs63 law tr cx shape md (by omega))
  exact single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+0) 44 (a+8+3) (by omega)).mp p)

theorem mark67 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+4) ∨ 2≤cost L k t (a+12) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact .inl (late tr law (by omega) (by omega) (by omega) done)
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+3) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := Beyond67.localStep _ ok
    (inputs67 law tr cx shape md (by omega))
  rcases g with p|p|p|p|p
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+3) 26 (a+4+1) (by omega)).mp p))
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+3) 30 (a+4+3) (by omega)).mp p))
  · exact .inr (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+3) 42 (a+12+1) (by omega)).mp p))
  · exact .inr (single tr law (by omega) (by omega) (by omega) (by decide : 2≤4)
      ((atSite L k (a+3) 44 (a+12+2) (by omega)).mp p))
  · exact .inr (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+3) 46 (a+12+3) (by omega)).mp p))

theorem mark71 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+4) ∨ 2≤cost L k t (a+16) ∨ 4≤cost L k t a ∨ 4≤cost L k t (a+8) ∨ 4≤cost L k t (a+12) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact .inl (late tr law (by omega) (by omega) (by omega) done)
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+4) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := Beyond71.localStep _ ok
    (inputs71 law tr cx shape md (by omega))
  rcases g with p|p|p|p|p|p|p
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+4) 24 (a+4+1) (by omega)).mp p))
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+4) 28 (a+4+3) (by omega)).mp p))
  · exact .inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+4) 48 (a+16+1) (by omega)).mp p)))
  · exact .inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+4) 52 (a+16+3) (by omega)).mp p)))
  · exact .inr (.inr (.inl (twice tr law (by omega) (by omega) (by omega)
      ⟨(atSite L k (a+4) 16 (a+1) (by omega)).mp p.1,
        fun v => p.2.1 ((atSite L k (a+4) 18 (a+2) (by omega)).mpr v),
        (atSite L k (a+4) 20 (a+3) (by omega)).mp p.2.2⟩)))
  · exact .inr (.inr (.inr (.inl (twice tr law (by omega) (by omega) (by omega)
      ⟨(atSite L k (a+4) 32 (a+8+1) (by omega)).mp p.1,
        fun v => p.2.1 ((atSite L k (a+4) 34 (a+8+2) (by omega)).mpr v),
        (atSite L k (a+4) 36 (a+8+3) (by omega)).mp p.2.2⟩))))
  · exact .inr (.inr (.inr (.inr (twice tr law (by omega) (by omega) (by omega)
      ⟨(atSite L k (a+4) 40 (a+12+1) (by omega)).mp p.1,
        fun v => p.2.1 ((atSite L k (a+4) 42 (a+12+2) (by omega)).mpr v),
        (atSite L k (a+4) 44 (a+12+3) (by omega)).mp p.2.2⟩))))

theorem mark75 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+20) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact late tr law (by omega) (by omega) (by omega) done
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+24) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have p := Beyond75.localStep _ ok
    (inputs75 law tr cx shape md (by omega))
  exact single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+24) 20 (a+20+3) (by omega)).mp p)

theorem mark91 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤cost L k t (a+28) ∨ 2≤cost L k t (a+36) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact .inl (late tr law (by omega) (by omega) (by omega) done)
  rw [show t=k/3-1 by omega]
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+27) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := Beyond91.localStep _ ok
    (inputs91 law tr cx shape md (by omega))
  rcases g with p|p|p
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+27) 30 (a+28+3) (by omega)).mp p))
  · exact .inr (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+27) 42 (a+36+1) (by omega)).mp p))
  · exact .inr (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+27) 46 (a+36+3) (by omega)).mp p))

#print axioms mark63
#print axioms mark67
#print axioms mark71
#print axioms mark75
#print axioms mark91
end BCert.Row12.Neighbors.Six.Extra.Beyond
