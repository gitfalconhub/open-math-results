import ReachBridge

/-! Shorten the eastern pairing of MoreCount so that the last
two pairs are available for the following 24-edge estimate. -/
namespace BCert.Row12.Neighbors.Six.Extra
open Window Pay
variable {L : Set Pos} {k a N t m : ℕ}

theorem Aligned.before26 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+96≤N) (md : a%120=51) (ht : k/3-1≤t) :
    26≤changes (Travel.sample L k t) a 80 := by
  obtain ⟨x,shape,cx⟩ := h.center
  have tr := h.tracks
  have p := at55 h law (by omega : a+24≤N) md ht
  have first := bonus75 law tr cx shape (by omega : (a+24)%120=75) (by omega)
  rw [show a+24-6=a+18 by omega] at first
  have west := credited (n:=6) tr law (by omega) (by omega) (by omega) ht p
    (by decide : 2+2≤6) first
  have mid := anchor103 law tr cx shape (by omega : (a+52)%120=103) (by omega)
  have z := (mid t ht).2.1
  rw [show a+52-2+1=a+48+3 by omega] at z
  have q := slot tr law (by omega) (by omega) (by omega) ht (by decide : 3≤4) z
  have last := bonus115 law tr cx shape (by omega : (a+64)%120=115) (by omega)
  rw [show a+64-6=a+58 by omega] at last
  have east := credited (n:=4) tr law (by omega) (by omega) (by omega) ht q
    (by decide : 1+2≤4) last
  by_cases high : 16≤changes (Travel.sample L k t) a 48
  · exact glue high east
  have blanks := More.west h law fit md ht p first high
  have one := ((More.mark107 h law fit md ht).resolve_left blanks.1).resolve_left blanks.2
  have two := ((More.mark111 h law fit md ht).resolve_left blanks.1).resolve_left blanks.2
  rcases two with x|x
  · have left := odd (n:=1) tr law (by omega) (by omega) (by omega) ht q
      (by decide : 0<1) one
    have right := credited (n:=3) tr law (by omega) (by omega) (by omega) ht x
      (by decide : 0+2≤3) last
    exact glue west (glue left right)
  have rest := pairs (n:=3) tr law (by omega : 19≤a+56) (by omega) (by omega) ht
  exact glue west (glue (glue q x) rest)

theorem Aligned.block42 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120+16≤N) (md : a%120=51) (ht : k/3-1≤t) :
    42≤changes (Travel.sample L k t) a 120 := by
  have left := h.before26 law (by omega : a+96≤N) md ht
  have mid := Reach.cross h law (by omega : a+80+34≤N) (by omega) (by omega) ht
  have last := fourSlots h law (by omega : a+80+24+32≤N) (by omega) ht
  exact glue left (glue mid last)

theorem Aligned.actual42 (h : Aligned L k N) (law : IsPSet L)
    (fit : a+120*m+16≤N) (md : a%120=51) (ht : k/3-1≤t) :
    42*m≤changes (Travel.sample L k t) a (120*m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact glue (ih (by omega)) (h.block42 law (by omega) (by omega) ht)

#print axioms Aligned.before26
#print axioms Aligned.block42
#print axioms Aligned.actual42
end BCert.Row12.Neighbors.Six.Extra
