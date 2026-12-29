import BeyondBudget
namespace BCert.Row12.Neighbors.Six.Extra
open Window Pay
variable {L : Set Pos} {k a N t n : ℕ}

/-- The last 72 edges of an aligned block. -/
theorem Aligned.final72 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+136≤N) (md : a%120=51) (ht : k/3-1≤t) :
    26≤changes (Travel.sample L k t) (a+48) 72 := by
  obtain ⟨x,shape,cx⟩ := h.center
  have tr := h.tracks
  have mid := anchor103 law tr cx shape (by omega : (a+52)%120=103) (by omega)
  have z := (mid t ht).2.1
  rw [show a+52-2+1=a+48+3 by omega] at z
  have q := slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) z
  have last := bonus115 law tr cx shape (by omega : (a+64)%120=115) (by omega)
  rw [show a+64-6=a+58 by omega] at last
  have east := credited (n:=4) tr law (by omega) (by omega) (by omega) ht q
    (by decide : 1+2≤4) last
  have mid := Reach.cross h law (by omega : a+80+34≤N) (by omega) (by omega) ht
  have rest := fourSlots h law (by omega : a+80+24+32≤N) (by omega) ht
  exact glue east (glue mid rest)

theorem Aligned.lossLeft (h : Aligned L k N) (law : IsPSet L) (fit : a+n+16≤N)
    (ht : k/3-1≤t) (short : n≤119) (md : (a+n)%120=51) :
    11*n≤30*changes (Travel.sample L k t) a n+250 := by
  by_cases high : 72≤n
  · have w := h.final72 law (by omega : a+n-120+136≤N) (by omega) ht
    rw [show a+n-120+48=a+(n-72) by omega] at w
    have d := coarse h law (by omega : a+(n-72)≤N) ht (by omega)
    have e := adjacent (Travel.sample L k t) a (n-72) 72
    rw [show n-72+72=n by omega] at e
    omega
  by_cases z : n<24
  · have v := coarse h law (by omega : a+n≤N) ht (by omega)
    omega
  by_cases v : 171≤a+n ∧ 40≤n
  · have f := Reach.cross h law (a:=a+(n-40)) (by omega) (by omega) (by omega) ht
    have l := fourSlots h law (a:=a+(n-40)+24) (by omega) (by omega) ht
    have q := glue f l
    have r := coarse h law (by omega : a+(n-40)≤N) ht (by omega)
    have e := adjacent (Travel.sample L k t) a (n-40) (24+16)
    rw [show n-40+(24+16)=n by omega] at e
    omega
  have last := front h law (a:=a+(n-24)) (by omega) (by omega) ht
  have e := adjacent (Travel.sample L k t) a (n-24) 24
  rw [show n-24+24=n by omega] at e
  by_cases high : 21≤a
  · have q := coarse h law (by omega : a+(n-24)≤N) ht high
    omega
  have q := startLoose h law (by omega : a+(n-24)≤N) ht
  by_cases c : n≤50 <;> omega

theorem Aligned.lossRight (h : Aligned L k N) (law : IsPSet L) (fit : a+136≤N)
    (ht : k/3-1≤t) (short : n≤119) (md : a%120=51) :
    11*n≤30*changes (Travel.sample L k t) a n+180 := by
  by_cases high : 80≤n
  · have p := h.before28 law (by omega : a+96≤N) md ht
    by_cases tail : 104≤n
    · have w := Reach.cross h law (by omega : a+80+34≤N) (by omega) (by omega) ht
      have d := coarse h law (by omega : a+104+(n-104)≤N) ht (by omega)
      have e := adjacent (Travel.sample L k t) a 104 (n-104)
      rw [show 104+(n-104)=n by omega,adjacent _ a 80 24] at e
      omega
    have d := coarse h law (by omega : a+80+(n-80)≤N) ht (by omega)
    have e := adjacent (Travel.sample L k t) a 80 (n-80)
    rw [show 80+(n-80)=n by omega] at e
    omega
  by_cases first : 20≤n
  · have p := h.firstEight law (by omega : a+96≤N) md ht
    by_cases later : 40≤n
    · have q := h.nextEight law (by omega : a+96≤N) md ht
      have d := coarse h law (by omega : a+40+(n-40)≤N) ht (by omega)
      have e := adjacent (Travel.sample L k t) a 40 (n-40)
      rw [show 40+(n-40)=n by omega,adjacent _ a 20 20] at e
      omega
    have d := coarse h law (by omega : a+20+(n-20)≤N) ht (by omega)
    have e := adjacent (Travel.sample L k t) a 20 (n-20)
    rw [show 20+(n-20)=n by omega] at e
    omega
  have d := coarse h law (by omega : a+n≤N) ht (by omega)
  omega

#print axioms Aligned.final72
#print axioms Aligned.lossLeft
#print axioms Aligned.lossRight
end BCert.Row12.Neighbors.Six.Extra
