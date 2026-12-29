import StitchGame
import StitchOrient
namespace BCert.Stitch
open Window Row12 Row12.Warm Row12.Neighbors.Six.Extra Row12.Progression
variable {L : Set Pos} {k a n : ℕ}

theorem signedBound (law : IsPSet L) (hk : 2≤k) (ha : 1≤a) (hn : a+n<k)
    (t m : ℕ) :
    let f := up (field L) (2*k) a t m
    let g := down (field L) (2*k) a t m
    changes (Travel.sample L k (t+m+1)) a n + total (missed f g) 0 n ≤
      total (active f g) 0 n :=
  orientation (secondLaws law) (dLaws law) (by omega) ha (by omega) t m

theorem signedRestriction (law : IsPSet L) (none : ¬Family) (h : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        45+120*h<k ∧ ∀ t m : ℕ, k/3-1≤t+m+1 →
          let f := up (field L) (2*k) 45 t m
          let g := down (field L) (2*k) 45 t m
          36*h + total (missed f g) 0 (120*h) ≤ total (active f g) 0 (120*h) := by
  obtain ⟨d,pos,ready⟩ := threeTenths law none h
  refine ⟨d,pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,md,all⟩ := ready u
  refine ⟨p,gt,hp,md,fun j => ?_⟩
  obtain ⟨big,_,req⟩ := all j
  exact ⟨big,fun t m ht =>
    le_trans (Nat.add_le_add_right (req _ ht) _) (signedBound law (by omega) (by decide) big t m)⟩

#print axioms signedBound
#print axioms signedRestriction
end BCert.Stitch
