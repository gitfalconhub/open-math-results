import BeyondTrim

namespace BCert.Row12.Neighbors.Six.Extra
open Window Progression
variable {L : Set Pos} {k a N t n : ℕ}

private theorem maxEdges (v : Word) (a n : ℕ) : changes v a n ≤ n := by
  unfold changes
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [total,delta]
    split <;> omega

theorem Aligned.trim44 (h : Aligned L k N) (law : IsPSet L) (fit : a+n+136≤N)
    (ht : k/3-1≤t) :
    11*n≤30*changes (Travel.sample L k t) a n+430 := by
  let b := 51+120*((a+68)/120)
  have lo : a≤b := by unfold b;omega
  have hi : b≤a+119 := by unfold b;omega
  have md : b%120=51 := by unfold b;omega
  by_cases early : a+n<b
  · by_cases start : a<21
    · have g := startLoose h law (by omega : a+n≤N) ht
      unfold b at early
      omega
    by_cases small : n≤105
    · have g := coarse h law (by omega : a+n≤N) ht (by omega)
      omega
    let c := b-120
    have lo' : c≤a := by unfold c;omega
    have cap : a-c≤13 := by unfold c;omega
    have g := h.lossRight law (by omega : c+136≤N) ht
      (by unfold c;omega : a-c+n≤119) (by unfold c;omega)
    rw [adjacent _ c (a-c) n,show c+(a-c)=a by omega] at g
    have p := maxEdges (Travel.sample L k t) c (a-c)
    omega
  let m := (a+n-b)/120
  let j := a+n-b-120*m
  have e : b+120*m+j=a+n := by unfold j m;omega
  have full := h.actual44 law (by omega : b+120*m+16≤N) md ht
  have left := h.lossLeft law (by omega : a+(b-a)+16≤N) ht (by omega) (by omega)
  have right := h.lossRight law (n:=j) (by omega : b+120*m+136≤N) ht
    (by unfold j m;omega) (by omega)
  have x := adjacent (Travel.sample L k t) a (b-a) (120*m+j)
  rw [show b-a+(120*m+j)=n by omega,show a+(b-a)=b by omega,adjacent _ b (120*m) j] at x
  omega

theorem allWindows44 (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        N < k ∧ ∀ t, k/3-1≤t →
          (∀ a m, a%120=51 → a+120*m≤N →
            44*m≤changes (Travel.sample L k t) a (120*m)) ∧
          (∀ a n, a+n≤N → 11*n≤30*changes (Travel.sample L k t) a n + 430) := by
  obtain ⟨d,hd,ps⟩ := alignedPrimes law none (N+136)
  refine ⟨d,hd,fun u => ?_⟩
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  refine ⟨p,gt,hp,md,fun j => ?_⟩
  have h := all j
  refine ⟨by have := h.tracks.high;omega,fun t ht => ⟨?_,?_⟩⟩
  · intro a m md fit
    exact h.actual44 law (by omega) md ht
  intro a n fit
  exact h.trim44 law (by omega) ht

#print axioms Aligned.trim44
#print axioms allWindows44
end BCert.Row12.Neighbors.Six.Extra
