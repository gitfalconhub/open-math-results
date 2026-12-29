import ReachInputs

/-! Count an occupied four-edge interval once. A second isolated
rise in its interior gives four changes. -/
namespace BCert.Row12.Neighbors.Six.Extra.Reach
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

theorem face (h : Aligned L k N) (law : IsPSet L)
    (fit : a+34≤N) (lo : 131≤a) (md : a%120=11) (ht : k/3-1≤t) :
    2≤cost L k t (a+8) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact late tr law (by omega) (by omega) (by omega) done
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+12-12) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have p := Reach143.localStep _ ok
    (inputs143 law tr cx shape (by omega : 143≤a+12) (by omega) (by omega))
  rw [show t=k/3-1 by omega]
  exact single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
    ((atSite L k (a+12-12) 44 (a+8+3) (by omega)).mp p)

theorem one (h : Aligned L k N) (law : IsPSet L)
    (fit : a+34≤N) (lo : 131≤a) (md : a%120=11) (ht : k/3-1≤t) :
    2≤cost L k t a ∨ 2≤cost L k t (a+12) ∨ 4≤cost L k t (a+8) := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact .inr (.inl (late tr law (by omega) (by omega) (by omega) done))
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+16-17) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := Reach135.localStep _ ok
    (inputs135 law tr cx shape (by omega : 147≤a+16) (by omega) (by omega))
  rw [show t=k/3-1 by omega]
  rcases g with p|p|p|p
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+16-17) 30 (a+3) (by omega)).mp p))
  · exact .inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+16-17) 50 (a+12+1) (by omega)).mp p)))
  · exact .inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+16-17) 54 (a+12+3) (by omega)).mp p)))
  refine .inr (.inr (twice tr law (by omega) (by omega) (by omega) ?_))
  exact ⟨(atSite L k (a+16-17) 42 (a+8+1) (by omega)).mp p.1,
    fun v => p.2.1 ((atSite L k (a+16-17) 44 (a+8+2) (by omega)).mpr v),
    (atSite L k (a+16-17) 46 (a+8+3) (by omega)).mp p.2.2⟩

theorem second (h : Aligned L k N) (law : IsPSet L)
    (fit : a+34≤N) (lo : 131≤a) (md : a%120=11) (ht : k/3-1≤t)
    (twin : retained L k (a+22)) :
    2≤cost L k t (a+4) ∨ 2≤cost L k t (a+12) ∨
      4≤cost L k t (a+20) ∨ 4≤cost L k t a := by
  have tr := h.tracks
  by_cases done : k/3≤t
  · exact .inr (.inl (late tr law (by omega) (by omega) (by omega) done))
  obtain ⟨x,shape,cx⟩ := h.center
  have big := tr.high
  have side := tr.side
  have ok := Counterflow.rules (temperature law)
    (strip (a:=a+16-14) (by omega : k%3≠0) (by omega) (by unfold width fastTime;omega))
  have g := Reach139.localStep _ ok
    (inputs139 law tr cx shape (by omega : 147≤a+16) (by omega) (by omega))
  rw [show t=k/3-1 by omega]
  rcases g with p|p|p|p|p|p|p
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+16-14) 28 (a+4+1) (by omega)).mp p))
  · exact .inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+16-14) 32 (a+4+3) (by omega)).mp p))
  · exact .inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 1≤4)
      ((atSite L k (a+16-14) 44 (a+12+1) (by omega)).mp p)))
  · exact .inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 2≤4)
      ((atSite L k (a+16-14) 46 (a+12+2) (by omega)).mp p)))
  · exact .inr (.inl (single tr law (by omega) (by omega) (by omega) (by decide : 3≤4)
      ((atSite L k (a+16-14) 48 (a+12+3) (by omega)).mp p)))
  · refine .inr (.inr (.inl (twice tr law (by omega) (by omega) (by omega) ?_)))
    have z := twin _ le_rfl
    exact ⟨(atSite L k (a+16-14) 60 (a+20+1) (by omega)).mp p,z.1,z.2.1⟩
  refine .inr (.inr (.inr (twice tr law (by omega) (by omega) (by omega) ?_)))
  exact ⟨(atSite L k (a+16-14) 20 (a+1) (by omega)).mp p.1,
    fun v => p.2.1 ((atSite L k (a+16-14) 22 (a+2) (by omega)).mpr v),
    (atSite L k (a+16-14) 24 (a+3) (by omega)).mp p.2.2⟩

#print axioms face
#print axioms one
#print axioms second
end BCert.Row12.Neighbors.Six.Extra.Reach
