import GameWindows

/-! Trace a final isolated zero to its last creation. Each witness
is an actual change at a site and a losing odd-odd position. -/
namespace BCert.Row12.LeftCertificate
open Travel BCert.Row12.Warm Early Progression Ends
variable {L : Set Pos} {k n r c : ℕ}

/-- A switch at a site in a three-site window. The neighboring answers
remain prescribed from this update through the last observation. -/
structure Turning (L : Set Pos) (k c n r : ℕ) : Prop where
  pos : 1 ≤ n
  time : n < horizon k
  lo : c ≤ r+1
  hi : r ≤ c+1
  old : ¬Hollow (Travel.sample L k n) c
  stable : ∀ u, n < u → u ≤ horizon k → Hollow (Travel.sample L k u) c
  move : event (Travel.sample L k) n r
  paid : Mark L k n r

theorem Turning.changed (h : Turning L k c n r) :
    ¬(Travel.sample L k n r ↔ Travel.sample L k (n+1) r) := by
  intro eq
  rcases h.move with ⟨a,b⟩ | ⟨_,a,b,_⟩
  · exact b (eq.mpr a)
  exact a (eq.mp b)

theorem last_missing {w : ℕ → Prop} (no : ¬w 1) (pos : 1 ≤ n) (yes : w n) :
    ∃ t, 1 ≤ t ∧ t < n ∧ ¬w t ∧ ∀ u, t < u → u ≤ n → w u := by
  induction n,pos using Nat.le_induction with
  | base => exact (no yes).elim
  | succ n hn ih =>
    by_cases before : w n
    · obtain ⟨t,a,b,c,d⟩ := ih before
      refine ⟨t,a,by omega,c,?_⟩
      intro u l h
      by_cases top : u=n+1
      · exact top.symm ▸ yes
      exact d u l (by omega)
    refine ⟨n,hn,by omega,before,?_⟩
    intro u l h
    rwa [show u=n+1 by omega]

theorem event_mark (law : IsPSet L) (hn : 1 ≤ n) (hr : 1 ≤ r) (fit : r+n+1 ≤ k)
    (h : event (Travel.sample L k) n r) : Mark L k n r := by
  by_contra no
  rcases h with ⟨a,b⟩ | ⟨a,b,d,e⟩
  · exact b (carryOne law hn hr fit no a)
  exact b (nextOne law hn hr fit no a d e)

theorem latest (law : IsPSet L) (hk : 5 ≤ k) (hc : 2 ≤ c) (fit : c+horizon k < k)
    (initial : ¬Hollow (Travel.sample L k 1) c)
    (last : Hollow (Probe L 1 k) c) : ∃ n r, Turning L k c n r := by
  have fin : Hollow (Travel.sample L k (horizon k)) c := by
    unfold Hollow
    rw [quick law hk (by omega),quick law hk (by omega),quick law hk (by omega)]
    exact last
  obtain ⟨n,a,b,z,g⟩ := last_missing (w:=fun t => Hollow (Travel.sample L k t) c)
    initial (by unfold horizon;omega : 1 ≤ horizon k) fin
  have h := g (n+1) (by omega) (by omega)
  have pay (t : ℕ) (l : c ≤ t+1) (u : t ≤ c+1) (ev : event (Travel.sample L k) n t) :
      ∃ n r, Turning L k c n r :=
    ⟨n,t,a,b,l,u,z,g,ev,event_mark law a (by omega) (by omega) ev⟩
  by_cases left : Travel.sample L k n (c-1)
  · by_cases right : Travel.sample L k n (c+1)
    · have bit : Travel.sample L k n c :=
        Classical.byContradiction fun off => z ⟨left,off,right⟩
      exact pay c (by omega) (by omega) (.inr ⟨h.1,h.2.1,bit,right⟩)
    exact pay (c+1) (by omega) (by omega) (.inl ⟨h.2.2,right⟩)
  exact pay (c-1) (by omega) (by omega) (.inl ⟨h.1,left⟩)

#print axioms Turning.changed
#print axioms last_missing
#print axioms event_mark
#print axioms latest

end BCert.Row12.LeftCertificate
