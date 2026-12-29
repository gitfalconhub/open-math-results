import BeyondRead
namespace BCert.Row12.Neighbors.Six.Extra
open Window More Pay
variable {L : Set Pos} {k a N t m : ℕ}

private theorem fiveCosts (L : Set Pos) (k t a : ℕ) :
    changes (Travel.sample L k t) a 20 =
      cost L k t a + (cost L k t (a+4) + (cost L k t (a+8) +
        (cost L k t (a+12) + cost L k t (a+16)))) := by
  rw [adjacent _ a 4 16,adjacent _ (a+4) 4 12,adjacent _ (a+4+4) 4 8,
    adjacent _ (a+4+4+4) 4 4]

theorem Aligned.firstEight (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    8≤changes (Travel.sample L k t) a 20 := by
  have p : 2≤cost L k t a := at55 h law (by omega) md ht
  have q := Beyond.mark63 h law fit md ht
  have s := Beyond.mark67 h law fit md ht
  have u := Beyond.mark71 h law fit md ht
  have w := two h.tracks law (by omega : 19≤a+12) (by omega) (by omega) ht
  rw [adjacent _ (a+12) 4 4,show a+12+4=a+16 by omega] at w
  change 2≤cost L k t (a+12)+cost L k t (a+16) at w
  rw [fiveCosts]
  omega

theorem Aligned.nextEight (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    8≤changes (Travel.sample L k t) (a+20) 20 := by
  have p := Beyond.mark75 h law fit md ht
  have q := More.mark79 h law fit md ht
  have s := Beyond.mark91 h law fit md ht
  have u := two h.tracks law (by omega : 19≤a+28) (by omega) (by omega) ht
  have w := two h.tracks law (by omega : 19≤a+32) (by omega) (by omega) ht
  rw [adjacent _ (a+28) 4 4] at u
  rw [adjacent _ (a+32) 4 4] at w
  change 2≤cost L k t (a+28)+cost L k t (a+32) at u
  change 2≤cost L k t (a+32)+cost L k t (a+36) at w
  rw [fiveCosts]
  change 8≤cost L k t (a+20)+(cost L k t (a+24)+(cost L k t (a+28)+
    (cost L k t (a+32)+cost L k t (a+36))))
  omega

theorem Aligned.before28 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    28≤changes (Travel.sample L k t) a 80 := by
  obtain ⟨x,shape,cx⟩ := h.center
  have tr := h.tracks
  have x₁ := h.firstEight law fit md ht
  have x₂ := h.nextEight law fit md ht
  have x₃ := two tr law (by omega : 19≤a+40) (by omega) (by omega) ht
  have mid := anchor103 law tr cx shape (by omega : (a+52)%120=103) (by omega)
  have z := (mid t ht).2.1
  rw [show a+52-2+1=a+48+3 by omega] at z
  have q := slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) z
  have last := bonus115 law tr cx shape (by omega : (a+64)%120=115) (by omega)
  rw [show a+64-6=a+58 by omega] at last
  have east := credited (n:=4) tr law (by omega) (by omega) (by omega) ht q
    (by decide : 1+2≤4) last
  exact glue x₁ (glue x₂ (glue x₃ east))

theorem Aligned.block44 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120+16≤N) (md : a%120=51) (ht : k/3-1≤t) :
    44≤changes (Travel.sample L k t) a 120 := by
  have left := h.before28 law (by omega : a+96≤N) md ht
  have mid := Reach.cross h law (by omega : a+80+34≤N) (by omega) (by omega) ht
  have last := fourSlots h law (by omega : a+80+24+32≤N) (by omega) ht
  exact glue left (glue mid last)

theorem Aligned.actual44 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120*m+16≤N) (md : a%120=51) (ht : k/3-1≤t) :
    44*m≤changes (Travel.sample L k t) a (120*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact glue (ih (by omega)) (h.block44 law (by omega) (by omega) ht)

#print axioms Aligned.firstEight
#print axioms Aligned.nextEight
#print axioms Aligned.before28
#print axioms Aligned.block44
#print axioms Aligned.actual44
end BCert.Row12.Neighbors.Six.Extra
