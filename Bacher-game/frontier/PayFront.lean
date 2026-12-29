import PayBudget

/-!
On the first six slots, leave room for a possible second rise
in the slot ending at residue 47. All assertions are about
actual changes at a single reading.
-/
namespace BCert.Row12.Neighbors.Six.Extra.Pay
open Window
variable {L : Set Pos} {k a r N t : ℕ}

private theorem late (tr : Tracks L k N) (law : IsPSet L)
    (lo : 6≤r) (fit : r≤N) (md : r%4=0) (ht : k/3≤t) :
    Travel.sample L k t r := by
  rcases ht.eq_or_lt with eq|gt
  · subst t
    exact tr.highBit law lo fit md
  have big := tr.high
  rw [future law (by omega) (by omega)]
  exact (tr.below _ (by omega) fit).mpr (by omega)

theorem at55 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+24≤N) (md : a%120=51) (ht : k/3-1≤t) :
    2≤changes (Travel.sample L k t) a 4 := by
  by_cases done : k/3≤t
  · exact slot h.tracks law (by omega) (by omega) (by omega) ht (by decide : 1≤4)
      (late h.tracks law (by omega) (by omega) (by omega) done)
  obtain ⟨x,shape,cx⟩ := h.center
  have z := single law h.tracks cx shape (by omega : (a+4)%120=55) (by omega)
  rw [show a+4-1=a+3 by omega] at z
  exact slot h.tracks law (by omega) (by omega) (by omega) ht (by decide : 3≤4)
    (by rw [show t=k/3-1 by omega];exact z)

theorem at43 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+24≤N) (md : a%120=43) (ht : k/3-1≤t) :
    (Travel.sample L k t (a-5) ∧ Travel.sample L k t (a-1)) ∨
    Travel.sample L k t (a+1) ∨ Travel.sample L k t (a+5) ∨ Travel.sample L k t (a+7) := by
  by_cases done : k/3≤t
  · exact .inr (.inl (late h.tracks law (by omega) (by omega) (by omega) done))
  obtain ⟨x,shape,cx⟩ := h.center
  rw [show t=k/3-1 by omega]
  exact bundle law h.tracks cx shape md fit

private theorem doubled (tr : Tracks L k N) (law : IsPSet L)
    (lo : 19≤a) (fit : a+4≤N) (md : a%4=3) (ht : k/3-1≤t)
    (left : Travel.sample L k t (a+1)) (right : retained L k (a+2)) :
    4≤changes (Travel.sample L k t) a 4 := by
  have b := right t ht
  have p := raise (n:=2) (tr.stableOdd law lo (by omega) md ht) b.1 (by decide : 1≤2) left
  have q := raise (n:=2) b.1 b.2.2 (by decide : 1≤2) b.2.1
  exact glue p q

theorem fourSlots (h : Aligned L k N) (law : IsPSet L)
    (fit : a+32≤N) (md : a%120=35) (ht : k/3-1≤t) :
    6≤changes (Travel.sample L k t) a 16 := by
  obtain ⟨x,shape,cx⟩ := h.center
  have tr := h.tracks
  have anchor := anchor47 law tr cx shape (by omega : (a+12)%120=47) (by omega)
  rw [show a+12-2=a+8+2 by omega] at anchor
  have seen := (anchor t ht).2.1
  rw [show a+8+2+1=a+8+3 by omega] at seen
  have west := two tr law (by omega : 19≤a) (by omega) (by omega) ht
  have m := slot tr law (by omega : 19≤a+8) (by omega) (by omega) ht (by decide : 3≤4) seen
  have cond := at43 h law (by omega : a+8+24≤N) (by omega) ht
  rw [show a+8-5=a+3 by omega,show a+8-1=a+4+3 by omega,
    show a+8+5=a+8+4+1 by omega,show a+8+7=a+8+4+3 by omega] at cond
  rcases cond with ⟨l,r⟩|l|r|r
  · have x1 := slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) l
    have x2 := slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) r
    exact le_trans (glue (glue x1 x2) m) (mono (by decide))
  · have x := doubled tr law (by omega) (by omega) (by omega) ht l anchor
    exact le_trans (glue west x) (mono (by decide))
  · exact glue west (glue m
      (slot tr law (by omega) (by omega) (by omega) ht (by decide : 1≤4) r))
  exact glue west (glue m
    (slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) r))

theorem front (h : Aligned L k N) (law : IsPSet L)
    (fit : a+40≤N) (md : a%120=27) (ht : k/3-1≤t) :
    10≤changes (Travel.sample L k t) a 24 := by
  have twin := (h.twin law).passage (by omega : a+8≤N) (by omega)
  rw [show a+8-6=a+2 by omega,show a+8-2=a+4+2 by omega] at twin
  have p := (twin.1 t ht).2.1
  have q := (twin.2.1 t ht).2.1
  rw [show a+2+1=a+3 by omega] at p
  rw [show a+4+2+1=a+4+3 by omega] at q
  have one := slot h.tracks law (by omega) (by omega) (by omega) ht (by decide : 3≤4) p
  have two := slot h.tracks law (by omega) (by omega) (by omega) ht (by decide : 3≤4) q
  exact glue (glue one two) (fourSlots h law (by omega) (by omega) ht)

#print axioms front
#print axioms at55
end BCert.Row12.Neighbors.Six.Extra.Pay
