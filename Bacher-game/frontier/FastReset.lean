import FastExchange

/-! Retain the even-column clearance as well as the later phase. -/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {m b j t : Nat}

theorem Sync.reset (p : Sync L m b) (R : Laws L)
    (prev : ∀ x ≥ (m-2)*b+1, Regular L (m-1) x)
    (init : ¬D L m (m*b)) :
    (∀ x, m*(b-1)<x → x%2=0 → ¬E L m x) ∧
    ∀ j ≥ m*b, Regular L m j := by
  have om := p.om
  have hm := p.hm
  have eb := p.eb
  have hb := p.hb
  have bg := p.toZone.space
  have st := Nat.mul_le_mul_left m (show 7 ≤ b-1 by omega)
  have pre : (m-2)*b+1 ≤ m*b := by rw [Nat.sub_mul];omega
  have ep : (m*b)%2=0 := by rw [Nat.mul_mod,eb,Nat.mul_zero]
  have ban (x : Nat) (hx : (m-2)*b+1 ≤ x) (ht : 2*m<x) (et : x%2=0) : ¬H L m x := by
    have a := evenOn (prev _ hx) (by omega) et
    intro h
    have e := (R.middle (by omega) ht).mp h
    exact e.2.1 (a.2.2.mpr e.2.2.1)
  have empty (x : Nat) (lo : m*(b-1)<x) (up : x ≤ m*b) (ev : x%2=0) : ¬E L m x := by
    have odd : (x-1)%2=1 := by omega
    by_cases near : x-1 ≤ (m-2)*b+1
    · have d := p.overlap R odd (by omega) near
      rwa [show x-1+1=x by omega] at d
    have o := evenOff (prev (x-1) (by omega)) (by omega) odd
    have q := oddRange (by omega : 3 ≤ m) (by omega) eb (by omega : m*(b-1) ≤ x-1)
      (by omega)
    exact noPrevious R (by omega) (by omega) q o.2.1 o.2.2
      (ban _ (by omega) (by omega) (by omega)) (by omega)
  suffices later : ∀ j ≥ m*b, Regular L m j by
    refine ⟨?_,later⟩
    intro x lo ev
    by_cases near : x≤m*b
    · exact empty x lo near ev
    have now := later x (by omega)
    rw [Regular,if_pos om] at now
    exact fun e => (by omega : ¬x%2=1) (now.1.mp e)
  intro j hj
  induction j using Nat.strongRecOn with
  | ind t ih =>
    have prior (s : Nat) (hs : s<t) (u : m*b ≤ s) :
        (E L m s ↔ s%2=1) ∧ (D L m s ↔ s%2=1) ∧ ¬H L m s := by
      have p' := ih s hs u
      rwa [Regular,if_pos om] at p'
    have splitN : m*b=m*(b-1)+m := by
      rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (by omega)]
    rw [Regular,if_pos om]
    by_cases ev : t%2=0
    · have hh : ¬H L m t := ban _ (by omega) (by omega) ev
      have en : ¬E L m t := by
        by_cases eq : t=m*b
        · exact empty _ (by omega) (by omega) ev
        intro e
        exact ((R.left (by omega : 2 ≤ m) (by omega : 2*m < t)).mp e).2.1
          ((prior (t-1) (by omega) (by omega)).1.mpr (by omega))
      have dn : ¬D L m t := by
        by_cases eq : t=m*b
        · rwa [eq]
        intro d
        exact ((R.right (by omega : 2 ≤ m) (by omega : 2*m < t)).mp d).2.1
          ((prior (t-1) (by omega) (by omega)).2.1.mpr (by omega))
      exact ⟨iff_of_false en (by omega),iff_of_false dn (by omega),hh⟩
    have odd : t%2=1 := by omega
    obtain ⟨a,d,_⟩ := evenOff (prev t (by omega)) (by omega) odd
    have last := prior (t-1) (by omega) (by omega)
    have lag : ¬E L m (t-m) := by
      by_cases yes : t-m ≤ m*b
      · exact empty _ (by omega) yes (by omega)
      intro e
      have v := (prior (t-m) (by omega) (by omega)).1.mp e
      omega
    have Ehere : E L m t := (R.left (by omega) (by omega)).mpr
      ⟨a,fun y => (by omega : ¬(t-1)%2=1) (last.1.mp y),lag,last.2.2⟩
    have hn : ¬H L m t :=
      fun z => ((R.middle (by omega : 2 ≤ m) (by omega : 2*m < t)).mp z).2.2.2.2 Ehere
    have Dhere : D L m t := (R.right (by omega) (by omega)).mpr
      ⟨d,fun y => (by omega : ¬(t-1)%2=1) (last.2.1.mp y),hn⟩
    exact ⟨iff_of_true Ehere odd,iff_of_true Dhere odd,hn⟩

#print axioms Sync.reset
end BCert.Advance.Fast
