import StitchFullGame
import MoreCount

/- The same threshold applies to a single compatible interval,
   to any subdivision, and to the signed relaxation. -/
namespace BCert.Stitch
open Window Row12 Row12.Warm Row12.Neighbors.Six.Extra Row12.Progression
variable {L : Set Pos}

theorem third (law : IsPSet L) (none : ¬Family) (h : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%360=359 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        27+120*h < k ∧ ∀ t m : ℕ, k/3-1≤t+m+1 →
          let f := up (field L) (2*k) 27 t m
          let g := down (field L) (2*k) 27 t m
          (40*h + total (missed f g) 0 (120*h) ≤ total (active f g) 0 (120*h)) ∧
          (∀ B, Limit (field L) (2*k) (t+m+1) 27 (120*h) B → 40*h≤B) := by
  obtain ⟨d,pos,ready⟩ := oneThird law none h
  refine ⟨d,pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,md,all⟩ := ready u
  refine ⟨p,gt,hp,md,fun j => ?_⟩
  obtain ⟨big,req⟩ := all j
  refine ⟨big,fun t m ht => ⟨?_,?_⟩⟩
  · exact le_trans (Nat.add_le_add_right (req _ ht) _)
      (signedBound law (by omega) (by decide) big t m)
  · exact fun _ lim => le_trans (req _ ht) (game law (by omega) (by decide) big lim)

theorem thirdTest (law : IsPSet L) (h : ℕ) (pos : 0<h)
    (test : ∀ d : ℕ, 0 < d → ∃ u : ℕ, ∀ p : ℕ, u < p → p.Prime → p%360=359 →
      ∃ j T : ℕ, let k := p^(d*j+1);
        k/3-1≤T+1 ∧ ∀ w, Reading (field L) (2*k) 27 (120*h) 0 T w →
          changes w 27 (120*h) < 40*h) : Family := by
  by_contra none
  obtain ⟨d,hd,hyp⟩ := third law none h
  obtain ⟨u,tests⟩ := test d hd
  obtain ⟨p,gt,hp,md,all⟩ := hyp u
  obtain ⟨j,T,ht,cap⟩ := tests p gt hp md
  have big := (all j).1
  have h1 := (all j).2 0 T (by omega)
  have h2 := h1.2 (40*h-1)
  rw [Nat.zero_add] at h2
  have z : 40*h≤40*h-1 := by
    apply h2
    apply (bestTile law (by omega) (by decide)).mpr
    intro w hw
    have := cap w hw
    omega
  omega

#print axioms third
#print axioms thirdTest
end BCert.Stitch
