import PowerRows

/-!
A small change count in any one interval of a suitable prime-power row
is enough. The cost version uses only the earlier word and the history
of the two kinds of active events.
-/
namespace BCert.Row12.Powers
open BCert.Window Progression
open scoped Classical
variable {L : Set Pos} {w k D a d u c : ℕ}

theorem mixedCost (law : IsPSet L) (hk : 5 ≤ k) (dense : Dense L k w)
    (hw : 1 < w) (ha : 1 ≤ a) (fit : a+d < k) :
    d+1 ≤ (Ends.edges (Probe L 1 k) a (a+d)+1)*(w-1) := by
  have h : Mixed (Probe L 1 k) a d w := by
    intro b l r
    obtain ⟨⟨x,xl,xr,yes⟩,⟨y,yl,yr,no⟩⟩ := dense.1 b (by omega) (by omega)
    rw [Ends.atHeap,Early.fast_probe law hk (by omega)] at yes no
    exact ⟨⟨x,xl,xr,yes⟩,⟨y,yl,yr,no⟩⟩
  rw [← Warm.sameCount]
  exact many hw h

theorem expensive (law : IsPSet L) (hk : 5 ≤ k) (dense : Dense L k w)
    (hw : 1 < w) (tiny : w^D < k) (ha : 1 ≤ a) (fit : a+d < k)
    (upper : Ends.edges (Probe L 1 k) a (a+d) ≤ c) :
    (d+1)^D < (c+1)^D * k := by
  have h := (mixedCost law hk dense hw ha fit).trans
    (Nat.mul_le_mul (Nat.add_le_add_right upper 1) (Nat.sub_le w 1))
  have p := Nat.pow_le_pow_left h D
  rw [mul_pow] at p
  exact lt_of_le_of_lt p (Nat.mul_lt_mul_of_pos_left tiny (by positivity))

/-- A sufficient condition in terms of the observed variation on
    one interval. The interval may be different at each power. -/
def Sparse (L : Set Pos) (k D : ℕ) :=
  ∃ a d, 1 ≤ a ∧ a+d < k ∧
    (Ends.edges (Probe L 1 k) a (a+d)+1)^D * k ≤ (d+1)^D

theorem family_of_sparse (law : IsPSet L) (D b : ℕ)
    (gap : ∀ p, b < p → p.Prime → p%2=1 →
      ∀ m, 0 < m → ∃ t, 0 < t ∧ Sparse L (p^(m*t+1)) D) :
    Family := by
  by_contra none
  obtain ⟨p,gt,hp,odd,m,hm,all⟩ := thin law none D (b+5)
  obtain ⟨t,pt,a,d,ha,fit,cheap⟩ := gap p (by omega) hp odd m hm
  obtain ⟨w,hw,small,dense⟩ := all t pt
  have big : 5 ≤ p^(m*t+1) := le_trans (by omega : 5 ≤ p) (Nat.le_self_pow (by omega) _)
  exact (not_lt.mpr cheap) (expensive law big dense hw small ha fit le_rfl)

/-- A bound available before counting any terminal changes. -/
noncomputable def charge (L : Set Pos) (k u a d : ℕ) :=
  Window.total (price (Travel.sample L k u) (Warm.active L k u)) a d

theorem cheap (law : IsPSet L) (hk : 5 ≤ k) (ha : 1 ≤ a)
    (fit : a+d+Early.horizon k≤k) (hu : 1 ≤ u) (ub : u ≤ Early.horizon k)
    (test : (charge L k u a d + 3)^D * k ≤ (d+1)^D) : Sparse L k D := by
  have up : Ends.edges (Probe L 1 k) a (a+d)+1 ≤ charge L k u a d + 3 := by
    have e := Warm.activeBound law hk ha fit hu ub
    unfold charge
    split_ifs at e <;> omega
  exact ⟨a,d,ha,by omega,
    (Nat.mul_le_mul_right k (Nat.pow_le_pow_left up D)).trans test⟩

#print axioms mixedCost
#print axioms expensive
#print axioms family_of_sparse
#print axioms cheap
end BCert.Row12.Powers
