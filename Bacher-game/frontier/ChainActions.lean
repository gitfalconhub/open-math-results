import ChainBand

/-!
Ho2ru, board note 2625693, proves the odd duplicate rule and the ratio-two
family. Here we use both in the proof for ratio four. We also handle equal
maxima directly because the position (1,x,3x,3x) occurs in the base case.
-/
namespace BCert.Chain
open Magnify Multiset
variable {L : Set Pos} {x y z c m : ℕ}

/-- For three even multiples, only the four listed moves remain. -/
theorem evenStep (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (xy : x<y) (yz : y<z) (ey : y%2=0) (ez : z%2=0)
    (unit : ¬Q L x y (z-1)) (middle : ¬Q L x (y-x) z)
    (small : ¬Q L x y (z-x)) (large : ¬Q L x y (z-y)) :
    Q L x y z := by
  refine ordered law (by omega) xy yz ?_ ?_ unit middle small large
  · exact down₂ law (by omega) (maxP law (by omega) (by omega) ez (by omega) (by omega))
  · exact down₁ law (by omega) (maxP law (by omega) (by omega) ez (by omega) (by omega))

theorem evenRatio (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (pm : 0 < m) (em : m%2=0) : R L x (m*x) := by
  exact (evenR law px (Nat.mul_pos pm px) ex (evenMul ex m)).mpr (ratio law px pm em)

theorem oddMultiple (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (big : 3 ≤ m) (odd : m%2=1) : Q L x x (m*x) := by
  have tall := Nat.mul_le_mul_right x big
  have eq : (m-1)*x+x=m*x := by
    rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have ec := evenMul ex m
  have base := evenRatio law px ex (by omega : 0 < m-1) (by omega)
  apply duplicate law (by omega) (by omega)
  · exact down₂ law (by omega) (maxP law (by omega) (by omega) ec (by omega) (by omega))
  · rw [evenR law px (by omega) ex ec,←eq, add law px (by omega)]
    exact fun bad => bad (ratio law px (by omega) (by omega))
  · exact down₁ law (by omega) (evenBand (j:=m-1) law (by omega) ex (by omega)
      (by omega) (by omega) (by omega) (by omega))
  · rw [show m*x-x=(m-1)*x by omega]
    exact Magnify.erase law px base

theorem noTwoOdd (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (big : 3 ≤ m) (odd : m%2=1) : ¬Q L x (2*x) (m*x) := by
  apply dropMiddle law px (by omega)
  rw [show 2*x-x=x by omega]
  exact oddMultiple law px ex big odd

theorem ratioTwo (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (pc : 0<c) : Q L x (2*x) (4*c*x) := by
  induction c with
  | zero => omega
  | succ c ih =>
    by_cases zero : c=0
    · subst c
      simpa only [Nat.mul_one] using consecutive law px ex
    have eq : 4*(c+1)*x=4*c*x+4*x := by ring
    have tall := Nat.mul_pos (by omega : 0<4*c) px
    apply evenStep law px ex (by omega) (by omega) (by omega) (evenMul ex _)
    · exact noHighTwo law px ex (by omega) (by omega)
    · rw [show 2*x-x=x by omega]
      exact Magnify.erase law px (evenRatio law px ex (by omega) (by omega))
    · rw [show 4*(c+1)*x-x=(4*c+3)*x by rw [eq,Nat.add_mul];omega]
      exact noTwoOdd law px ex (by omega) (by omega)
    · apply subtract₃ (t:=2*x) law (by simp) (by omega) (by omega)
      rw [show 4*(c+1)*x-2*x-2*x=4*c*x by omega]
      exact ih (by omega)

theorem eraseUpper (law : IsPSet L) (py : 0<y)
    (hit : R L x y) : ¬Q L x y y := by
  rw [swap₁₃]
  apply Magnify.erase law py
  unfold R at *
  rw [cons_swap]
  exact hit

theorem equalTop (law : IsPSet L) (px : 0<x) (ex : x%2=0)
    (xy : x<y) (ey : y%2=0)
    (no : ¬R L x y) (other : ¬Q L x (y-x) y) : Q L x y y := by
  have sx : 1<x := by omega
  have sy : 1<y := by omega
  have low : ¬Q L y y (x-1) := by
    apply down₁ law sy
    rw [swap₂₃]
    exact maxP law (by omega) (by omega) ey (by omega) (by omega)
  have high : ¬Q L x y (y-1) := by
    apply down₁ law sx
    rw [swap₂₃]
    exact maxP law (by omega) (by omega) ey (by omega) (by omega)
  have alt : ¬Q L x y (y-x) := by rw [swap₂₃];exact other
  have ch : children [y,y,x,1] =
      [[y,x,1],[y-x,y,x,1],[y-1,y,x,1],[y-x,y,x,1],[y-1,y,x,1],[x-1,y,y,1]] := by
    simp [children,picks,play,max_eq_left xy.le,min_eq_right xy.le,xy.ne',
      max_eq_left sx.le,min_eq_right sx.le,sx.ne',
      max_eq_left sy.le,min_eq_right sy.le,sy.ne']
  apply (law _).mpr
  intro t ht
  obtain ⟨q,hq,rfl⟩ := (move_iff [y,y,x,1] (by simp;omega) t).mp ht
  rw [ch] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  · exact no
  · exact alt
  · exact high
  · exact alt
  · exact high
  · exact low

theorem threeThree (law : IsPSet L) (px : 0<x) (ex : x%2=0) :
    Q L x (3*x) (3*x) := by
  apply equalTop law px ex (by omega) (by omega) (thrice law px ex)
  rw [show 3*x-x=2*x by omega]
  exact noTwoOdd law px ex (by decide) (by decide)

#print axioms evenStep
#print axioms oddMultiple
#print axioms noTwoOdd
#print axioms ratioTwo
#print axioms equalTop
#print axioms threeThree
end BCert.Chain
