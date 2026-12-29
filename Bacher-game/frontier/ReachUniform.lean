import ReachTrim
namespace BCert.Row12.Neighbors.Six.Extra
open Window Pay Progression
variable {L : Set Pos} {k a N t n : ℕ}

theorem rightLoss (h : Aligned L k N) (law : IsPSet L) (fit : a+n+16≤N)
    (ht : k/3-1≤t) (short : n≤119) (md : a%120=51) :
    7*n≤20*changes (Travel.sample L k t) a n+158 := by
  by_cases large : 80≤n
  · have u := h.before26 law (by omega : a+96≤N) md ht
    have v := coarse h law (by omega : a+80+(n-80)≤N) ht (by omega)
    have e := adjacent (Travel.sample L k t) a 80 (n-80)
    rw [show 80+(n-80)=n by omega] at e
    omega
  by_cases med : 48≤n
  · obtain ⟨x,shape,cx⟩ := h.center
    have p := at55 h law (by omega : a+24≤N) md ht
    have first := bonus75 law h.tracks cx shape (by omega : (a+24)%120=75) (by omega)
    rw [show a+24-6=a+18 by omega] at first
    have u : 14≤changes (Travel.sample L k t) a 48 :=
      credited (n:=6) h.tracks law (by omega) (by omega) (by omega) ht p
        (by decide : 2+2≤6) first
    have v := coarse h law (by omega : a+48+(n-48)≤N) ht (by omega)
    have e := adjacent (Travel.sample L k t) a 48 (n-48)
    rw [show 48+(n-48)=n by omega] at e
    omega
  have z := coarse h law (by omega : a+n≤N) ht (by omega)
  omega

theorem Aligned.trim (h : Aligned L k N) (law : IsPSet L) (fit : a+n+16≤N)
    (ht : k/3-1≤t) :
    7*n≤20*changes (Travel.sample L k t) a n+316 := by
  let b := 51+120*((a+68)/120)
  have lo : a≤b := by unfold b;omega
  have hi : b≤a+119 := by unfold b;omega
  have md : b%120=51 := by unfold b;omega
  by_cases early : a+n<b
  · by_cases start : 21≤a
    · have g := coarse h law (by omega : a+n≤N) ht start
      omega
    have g := startLoose h law (by omega : a+n≤N) ht
    unfold b at early
    omega
  let m := (a+n-b)/120
  let j := a+n-b-120*m
  have e : b+120*m+j=a+n := by unfold j m;omega
  have full := h.actual42 law (by omega : b+120*m+16≤N) md ht
  have left := leftLoss h law (by omega : a+(b-a)+16≤N) ht (by omega) (by omega)
  have right := rightLoss h law (by omega : b+120*m+j+16≤N) ht
    (by unfold j m;omega) (by omega)
  have x := adjacent (Travel.sample L k t) a (b-a) (120*m+j)
  rw [show b-a+(120*m+j)=n by omega,show a+(b-a)=b by omega,adjacent _ b (120*m) j] at x
  omega

theorem allWindows (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        N < k ∧ ∀ t, k/3-1≤t →
          (∀ a m, a%120=51 → a+120*m≤N →
            42*m≤changes (Travel.sample L k t) a (120*m)) ∧
          (∀ a n, a+n≤N → 7*n≤20*changes (Travel.sample L k t) a n + 316) := by
  obtain ⟨d,hd,ps⟩ := alignedPrimes law none (N+16)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  refine ⟨p,gt,hp,md,fun j => ?_⟩
  have h := all j
  refine ⟨by have := h.tracks.high;omega,fun t ht => ⟨?_,?_⟩⟩
  · intro a m md fit
    exact h.actual42 law (by omega) md ht
  intro a n fit
  exact h.trim law (by omega) ht

#print axioms rightLoss
#print axioms Aligned.trim
#print axioms allWindows
end BCert.Row12.Neighbors.Six.Extra
