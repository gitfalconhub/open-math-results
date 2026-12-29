import Left35Packed

/-!
Replace the first fourteen ordinary inputs by the existing Tracks
hypothesis and apply the local core to an actual game. Deep contains
only the nine remaining ordinary bits on rows k−2 through k−5.
The earlier ordinary pair is at physical sites a+9,a+10.
-/
namespace BCert.Counterflow.FixedPair
open BCert.Row12 BCert.Row12.Horizon BCert.Row12.Powers BCert.Row12.Neighbors
variable {L : Set Pos} {k a N j : ℕ}

structure Deep (w : Surface) : Prop where
  m14 : ¬w.E 4 0 22
  m15 : w.E 4 0 28
  m16 : ¬w.E 4 0 34
  m17 : w.E 6 3 26
  m18 : ¬w.E 6 3 34
  m19 : w.E 6 3 42
  m20 : ¬w.E 8 4 30
  m21 : w.E 8 4 40
  m22 : w.E 10 4 32

theorem terminalOff (law : IsPSet L) (hk : 12≤k) (a j : ℕ) :
    Ends.atHeap L k (a+j) ↔ ¬(read L k a).E 0 0 (22+2*j) := by
  rw [←fast_read law (by omega)]
  unfold Advance.Fast.endRead
  rw [(zone law hk).final]
  simp only [read,excerpt,col,Advance.Fast.site,Nat.sub_zero]
  rw [Nat.mul_comm (fastTime k-1)]
  rw [show 2*k*(fastTime k-1)+2*(a+1)+(22+2*j)-24 =
    2*k*(fastTime k-1)+2*(a+j) by omega]

theorem beforeTwo (L : Set Pos) (k a j : ℕ) :
    (read L k a).E 0 5 (22+2*j) ↔ Travel.sample L k (k/3-2) (a+j) := by
  simp only [read,excerpt,col,Nat.sub_zero,Travel.sample,Travel.slot]
  rw [show fastTime k-1-5=2*(k/3-2) by unfold fastTime;omega,Nat.mul_comm (2*(k/3-2))]
  rw [show 2*k*(2*(k/3-2))+2*(a+1)+(22+2*j)-24 =
    2*k*(2*(k/3-2))+2*(a+j) by omega]
  rfl

theorem given (law : IsPSet L) (tr : Tracks L k N) (lo : 17≤a)
    (fit : a+9≤N) (md : a%4=2) (dep : Deep (read L k a)) :
    Input (read L k a) := by
  have big := tr.high
  have side := tr.side
  have hk : 12≤k := by omega
  have hi : a+19≤width k := by unfold width fastTime;omega
  have ok := rules (temperature law) (strip (by omega : k%3≠0) lo hi)
  have row (u : ℕ) (hu : u≤9) :
      (read L k a).E 0 0 (22+2*u) ↔ u%2=1 := by
    have test := (tr.below (a+u) (by omega) (by omega)).symm.trans (terminalOff law hk a u)
    by_cases e : u%2=1
    · exact iff_of_true (Classical.byContradiction fun no =>
        (by omega : ¬(a+u)%2=0) (test.mpr no)) e
    exact iff_of_false (test.mp (by omega)) e
  have up (u : ℕ) (hu : u≤8) (ev : u%2=0)
      (on : (light 2 0 (20+2*u) && day 2 0==1) = true) :
      (read L k a).E 2 0 (20+2*u) ↔ u%4=2 := by
    have key := (upper_read (a:=a) (j:=u) law hk (by omega) (by omega)).trans
      (tr.top _ (by omega) (by omega) (by omega))
    by_cases e : u%4=2
    · exact iff_of_true (Classical.byContradiction fun no =>
        ok.invH 2 0 (20+2*u) 0 on (fun h => (by omega : ¬(a+u)%4=2) (key.mp h)) no) e
    exact iff_of_false (fun v => ok.invH 2 0 (20+2*u) 1 on v (key.mpr (by omega))) e
  exact ⟨(row 1 (by decide)).mpr rfl,fun v => (by decide : ¬2%2=1) ((row 2 (by decide)).mp v),
    (row 3 (by decide)).mpr rfl,fun v => (by decide : ¬4%2=1) ((row 4 (by decide)).mp v),
    (row 5 (by decide)).mpr rfl,fun v => (by decide : ¬6%2=1) ((row 6 (by decide)).mp v),
    (row 7 (by decide)).mpr rfl,fun v => (by decide : ¬8%2=1) ((row 8 (by decide)).mp v),
    (row 9 (by decide)).mpr rfl,
    fun v => (by decide : ¬0%4=2) ((up 0 (by decide) rfl rfl).mp v),
    (up 2 (by decide) rfl rfl).mpr rfl,
    fun v => (by decide : ¬4%4=2) ((up 4 (by decide) rfl rfl).mp v),
    (up 6 (by decide) rfl rfl).mpr rfl,
    fun v => (by decide : ¬8%4=2) ((up 8 (by decide) rfl rfl).mp v),
    dep.m14,dep.m15,dep.m16,dep.m17,dep.m18,dep.m19,dep.m20,dep.m21,dep.m22⟩

theorem game (law : IsPSet L) (tr : Tracks L k N) (lo : 17≤a)
    (fit : a+9≤N) (md : a%4=2) (dep : Deep (read L k a)) :
    retained L k (a+7) ∧
      ((read L k a).E 0 4 40 ∨ (read L k a).E 1 5 42) ∧
      (Travel.sample L k (k/3-2) (a+9) → ¬Travel.sample L k (k/3-2) (a+10)) := by
  have big := tr.high
  have side := tr.side
  have hi : a+19≤width k := by unfold width fastTime;omega
  have ok := rules (temperature law) (strip (by omega : k%3≠0) lo hi)
  obtain ⟨l,b,c,d,e,f,origin⟩ := localStep _ ok (given law tr lo fit md dep)
  refine ⟨?_,origin,?_⟩
  · intro t ht
    unfold isolated
    rw [show a+7+1=a+8 by omega,show a+7+2=a+9 by omega]
    rcases lt_trichotomy t (k/3) with lt|eq|gt
    · rw [show t=k/3-1 by omega]
      exact ⟨fun v => l ((beforePrior L k a 7).mpr v),(beforePrior L k a 8).mp b,
        fun v => c ((beforePrior L k a 9).mpr v)⟩
    · subst t
      exact ⟨fun v => d ((prior L k a 7).mpr v),(prior L k a 8).mp e,
        fun v => f ((prior L k a 9).mpr v)⟩
    rw [future law (by omega) (by omega)]
    exact ⟨fun v => (by omega : ¬(a+7)%2=0) ((tr.below _ (by omega) (by omega)).mp v),
      (tr.below _ (by omega) (by omega)).mpr (by omega),
      fun v => (by omega : ¬(a+9)%2=0) ((tr.below _ (by omega) (by omega)).mp v)⟩
  intro v u
  rcases origin with west|north
  · exact ok.main 0 4 40 4 rfl ((beforeTwo L k a 9).mpr v) west
  exact ok.main 0 5 42 1 rfl north ((beforeTwo L k a 10).mpr u)

#print axioms terminalOff
#print axioms beforeTwo
#print axioms given
#print axioms game
end BCert.Counterflow.FixedPair

