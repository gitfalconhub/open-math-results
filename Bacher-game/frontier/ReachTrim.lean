import ReachCount
namespace BCert.Row12.Neighbors.Six.Extra
open Window Pay
variable {L : Set Pos} {k a b N t n : ℕ}

theorem adjacent (v : Word) (a n m : ℕ) :
    changes v a (n+m) = changes v a n + changes v (a+n) m := by
  unfold changes
  rw [splitCost (by omega : n≤n+m),Nat.add_sub_cancel_left]

theorem coarse (h : Aligned L k N) (law : IsPSet L) (fit : a+n≤N)
    (ht : k/3-1≤t) (low : 21≤a) :
    n≤4*changes (Travel.sample L k t) a n+8 := by
  by_cases tiny : n≤8
  · omega
  let b := 21 + 4*((a-18)/4)
  let m := (a+n-b-6)/8
  have lo : a≤b := by unfold b;omega
  have above : b≤a+3 := by unfold b;omega
  have top : b+(8*m+6)≤a+n := by unfold m;omega
  have count := h.tracks.persistent law (by omega : 21≤b) (m:=m)
    (by omega) (by unfold b;omega)
  have z := le_trans count (kept_le _ _ _ _ ht)
  have l : changes (Travel.sample L k t) b (8*m+6) ≤
      changes (Travel.sample L k t) a n := by
    unfold changes
    rw [splitCost (by omega : b-a≤n),show a+(b-a)=b by omega]
    exact le_trans (mono (by omega : 8*m+6≤n-(b-a))) (Nat.le_add_left _ _)
  unfold m at *
  omega

theorem startLoose (h : Aligned L k N) (law : IsPSet L) (fit : a+n≤N)
    (ht : k/3-1≤t) :
    n≤4*changes (Travel.sample L k t) a n+26 := by
  by_cases low : 21≤a
  · have z := coarse h law fit ht low
    omega
  by_cases small : a+n≤26
  · omega
  have z := h.tracks.persistent law (a:=21) (by decide) (m:=(a+n-27)/8)
    (by omega) (by decide)
  have x := le_trans z (kept_le _ _ _ _ ht)
  have w : changes (Travel.sample L k t) 21 (8*((a+n-27)/8)+6) ≤
      changes (Travel.sample L k t) a n := by
    unfold changes
    rw [splitCost (by omega : 21-a≤n),show a+(21-a)=21 by omega]
    exact le_trans (mono (by omega : 8*((a+n-27)/8)+6≤n-(21-a))) (Nat.le_add_left _ _)
  omega

theorem leftLoss (h : Aligned L k N) (law : IsPSet L) (fit : a+n+16≤N)
    (ht : k/3-1≤t) (short : n≤119) (md : (a+n)%120=51) :
    7*n≤20*changes (Travel.sample L k t) a n+158 := by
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
  omega

#print axioms coarse
#print axioms startLoose
#print axioms leftLoss
end BCert.Row12.Neighbors.Six.Extra
