import StitchCost
import AnchorCount
import SecondGame

/- Bridge to the original game and to the 36-per-120 obstruction. -/
namespace BCert.Stitch
open Window Row12 Row12.Warm Row12.Neighbors.Six.Extra Row12.Progression
variable {L : Set Pos} {k a n T B : ℕ}

theorem dLaws (law : IsPSet L) : DLaws (field L) :=
  fun hi hj => stepD law hi hj

theorem game (law : IsPSet L) (hk : 2≤k) (ha : 1≤a) (hn : a+n<k)
    (h : Limit (field L) (2*k) T a n B) :
    changes (Travel.sample L k T) a n ≤ B :=
  upper (secondLaws law) (dLaws law) (by omega) ha (by omega) h

theorem restriction (law : IsPSet L) (none : ¬Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        45+120*m<k ∧ ∀ T B, k/3-1≤T →
          Limit (field L) (2*k) T 45 (120*m) B → 36*m≤B := by
  obtain ⟨d,pos,h⟩ := threeTenths law none m
  refine ⟨d,pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,md,all⟩ := h u
  refine ⟨p,gt,hp,md,fun j => ?_⟩
  obtain ⟨big,_,req⟩ := all j
  exact ⟨big,fun T B ht cap =>
    le_trans (req T ht) (game law (by omega) (by decide) big cap)⟩

theorem sufficient (law : IsPSet L) (m : ℕ)
    (test : ∀ d : ℕ, 0<d → ∃ u : ℕ, ∀ p : ℕ, u<p → p.Prime → p%360=359 →
      ∃ j T B : ℕ, let k := p^(d*j+1);
        k/3-1≤T ∧ Limit (field L) (2*k) T 45 (120*m) B ∧ B<36*m) : Family := by
  by_contra none
  obtain ⟨d,pos,h⟩ := restriction law none m
  obtain ⟨u,t⟩ := test d pos
  obtain ⟨p,gt,hp,md,all⟩ := h u
  obtain ⟨j,T,B,ht,cap,lo⟩ := t p gt hp md
  exact (not_lt.mpr ((all j).2 T B ht cap)) lo

#print axioms dLaws
#print axioms game
#print axioms restriction
#print axioms sufficient
end BCert.Stitch
