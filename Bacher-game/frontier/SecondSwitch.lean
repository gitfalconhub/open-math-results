import SecondChanges

/-! A last change is an actual flip. The site keeps its new answer
through the observation horizon. -/
namespace BCert.Row12.SecondStrip
open Travel BCert.Row12.Warm Early Progression Ends LeftCertificate
variable {L : Set Pos} {k j a n r c : ℕ}

theorem last_bad {w : ℕ → Prop} (no : ¬w j) (pos : j ≤ n) (yes : w n) :
    ∃ t, j ≤ t ∧ t < n ∧ ¬w t ∧ ∀ u, t < u → u ≤ n → w u := by
  induction n,pos using Nat.le_induction with
  | base => exact (no yes).elim
  | succ n hn ih =>
    by_cases before : w n
    · obtain ⟨t,a,b,d,e⟩ := ih before
      refine ⟨t,a,by omega,d,?_⟩
      intro u l h
      by_cases top : u=n+1
      · exact top.symm ▸ yes
      exact e u l (by omega)
    refine ⟨n,hn,by omega,before,?_⟩
    intro u l h
    rwa [show u=n+1 by omega]

structure Switch (L : Set Pos) (k n r : ℕ) : Prop where
  pos : 1 ≤ n
  time : n < horizon k
  changed : ¬(Travel.sample L k n r ↔ Travel.sample L k (n+1) r)
  stable : ∀ u, n < u → u ≤ horizon k →
    (Travel.sample L k u r ↔ Probe L 1 k r)

theorem site (law : IsPSet L) (big : 5 ≤ k) (rpos : 1 ≤ r)
    (start : 1 ≤ j) (stop : j ≤ horizon k)
    (mismatch : ¬(Travel.sample L k j r ↔ Probe L 1 k r)) :
    ∃ n, j ≤ n ∧ Switch L k n r := by
  obtain ⟨n,a,b,d,e⟩ := last_bad
    (w:=fun t => Travel.sample L k t r ↔ Probe L 1 k r)
    mismatch stop (quick law big rpos)
  exact ⟨n,a,by omega,b,fun f => d (f.trans (e (n+1) (by omega) (by omega))),e⟩

def Band (L : Set Pos) (k j a b : ℕ) :=
  ∃ r n, a ≤ r ∧ r ≤ b ∧ j ≤ n ∧ Switch L k n r

theorem band {b : ℕ} (law : IsPSet L) (big : 5 ≤ k) (pa : 1 ≤ a)
    (start : 1 ≤ j) (stop : j ≤ horizon k)
    (wrong : ¬∀ u, a ≤ u → u ≤ b → (Travel.sample L k j u ↔ Probe L 1 k u)) :
    Band L k j a b := by
  by_contra absent
  apply wrong
  intro u lo hi
  by_contra diff
  obtain ⟨n,d,e⟩ := site law big (by omega) start stop diff
  exact absent ⟨u,n,lo,hi,d,e⟩

def Three (L : Set Pos) (k : ℕ) :=
  Band L k 1 2 4 ∧ Band L k 1 6 7 ∧ Band L k 2 8 13

theorem switches (law : IsPSet L) (align : 465585120 ∣ k+1)
    (fin : ∀ r, 2 ≤ r → r ≤ 13 → (Probe L 1 k r ↔ r%2=0)) :
    Three L k := by
  have h := Nat.le_of_dvd (by omega : 0 < k+1) align
  have big : 5 ≤ k := by omega
  have sub : 55440 ∣ k+1 := dvd_trans (by decide : 55440 ∣ 465585120) align
  obtain ⟨f,g⟩ := first_sample law sub
  have endpt : 2 ≤ horizon k := by unfold horizon;omega
  refine ⟨band law big (by decide) (by decide) (by omega) ?_,
    band law big (by decide) (by decide) (by omega) ?_,
    band law big (by decide) (by decide) endpt ?_⟩
  · intro p
    have a := (p 2 (by decide) (by decide)).trans (fin 2 (by decide) (by decide))
    have b := (p 3 (by decide) (by decide)).trans (fin 3 (by decide) (by decide))
    have c := (p 4 (by decide) (by decide)).trans (fin 4 (by decide) (by decide))
    exact (by decide : ¬(3:ℕ)%2=0) (b.mp (f (a.mpr rfl) (c.mpr rfl)))
  · intro p
    have a := (p 6 (by decide) (by decide)).trans (fin 6 (by decide) (by decide))
    have b := (p 7 (by decide) (by decide)).trans (fin 7 (by decide) (by decide))
    exact (by decide : ¬(7:ℕ)%2=0) (b.mp (g (a.mpr rfl)))
  intro p
  exact second law align (fun r l u => (p r l u).trans (fin r (by omega) u))

#print axioms last_bad
#print axioms site
#print axioms band
#print axioms switches

end BCert.Row12.SecondStrip
