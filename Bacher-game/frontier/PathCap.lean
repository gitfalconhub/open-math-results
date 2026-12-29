import PathGame
import ThirdGame

/-! A profile can leave the observed range. When it does, pay for
a possible rise using an independent test on the preceding row. -/
namespace BCert.Row12.Cuts
open Travel BCert.Row12.Warm Early Crossing Falling Progression
open BCert.Second.Gap (unit rise north phase)
open BCert.Paths (price)
variable {L : Set Pos} {k j r a n u t : ℕ}
noncomputable section

def possible (L : Set Pos) (k j r : ℕ) :=
  ¬north (field L) (2*k) (mid k j (r+1)) ∧
    (westZero L k j r ∨ phase (field L) (2*k) (mid k j r))

theorem allow (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (hr : 1 ≤ r) (fit : r+1 < k) (h : rise (Travel.sample L k (j+1)) r) :
    possible L k j r := by
  obtain ⟨z,o⟩ := h
  rw [←out_eq L k j] at o
  refine ⟨((BCert.Second.Gap.outRule (secondLaws law)
    (band_ok hk hj (by omega) fit)).mp o).1,?_⟩
  by_cases w : westZero L k j r
  · exact .inl w
  have q := (Falling.initial law hk hj hr (by omega) z w).1
  exact .inr (BCert.Second.Gap.enter (secondLaws law) (band_ok hk hj hr (by omega)) q).2

/-- Only sample times 1 to t may be observed. For t = 0 the test
does not use any entries of the target row. -/
def cap (L : Set Pos) (k t j r : ℕ) :=
  if j ≤ t then unit (rise (Travel.sample L k j) r)
  else if j ≤ 1 then 1 else unit (possible L k (j-1) r)

theorem covers (law : IsPSet L) (hk : 5 ≤ k) (hr : 1 ≤ r)
    (fit : r+1 < k) (t j : ℕ) :
    unit (rise (Travel.sample L k j) r) ≤ cap L k t j r := by
  unfold cap
  split
  · exact le_rfl
  split
  · unfold unit; split <;> omega
  have imp : rise (Travel.sample L k j) r → possible L k (j-1) r := by
    have h := allow law hk (show 1≤j-1 by omega) hr fit
    rwa [show j-1+1=j by omega] at h
  unfold unit
  grind

def valid (k a n : ℕ) (p : ℕ → ℕ) :=
  p a = horizon k ∧ ∀ r, a ≤ r → r ≤ a+n → 1 ≤ p r ∧ p r ≤ horizon k

def budget (L : Set Pos) (k t a n : ℕ) (p : ℕ → ℕ) :=
  2*BCert.Paths.price (meter L k (a+n)) (horizon k) a n p
    (fun r => cap L k t (p (r+1)) r) + 1

theorem variation (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a) (fit : a+n < k)
    {p : ℕ → ℕ} (path : valid k a n p) (t : ℕ) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ budget L k t a n p :=
  physical law hk ha fit path.1 path.2
    (fun r lo hi => covers law hk (by omega) (by omega) t (p (r+1)))

theorem family_by_paths (law : IsPSet L) (c D M : ℕ)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ u, 0 < u ∧ let k := p^(m*u+1);
        5 ≤ k ∧ ∃ t a n f, 1 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧ valid k a n f ∧
          (3*M+1)*budget L k t a n f < M*n) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := Powers.nearThird law none D M c
  obtain ⟨u,hu,hk,t,a,n,f,ha,fit,wide,hf,win⟩ := low p g hp o m hm
  have x := bs u hu a n ha fit wide
  have y := Nat.mul_le_mul_left (3*M+1) (variation law hk ha fit hf t)
  exact (not_lt.mpr (le_trans x y)) win

#print axioms allow
#print axioms covers
#print axioms variation
#print axioms family_by_paths
end
end BCert.Row12.Cuts
