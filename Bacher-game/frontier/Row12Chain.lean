import Row12Joint

/- One game position decides all sufficiently large compatible multiples
   for every seed of the form 1,2,4p. -/
namespace BCert.Row12
open PairWindow (pair)
variable {L : Set Pos} {p k : ℕ}

def aligned (p k : ℕ) := Good (members [8*p*k,4*p,2,1])

/-- The proposed third heap 4p must itself be positive.
    This is the first aligned point above the new threshold. -/
theorem crosses (hp : 0<p) (hk : p<k) : T (2*p) ≤ 2*(2*p*k) := by
  have le := Nat.mul_le_mul_left p (show p+1 ≤ k by omega)
  rw [T,if_neg (by omega)]
  ring_nf at le ⊢
  omega

theorem pair_mul (law : IsPSet L) (hp : 0<p) (hk : 0<k) :
    pair p (2*p*k) ∈ L := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k
      rw [Nat.mul_one,two_mul,PairWindow.swap,PairWindow.subtract law p p hp hp]
      exact PairWindow.diag law _ hp
    have a : 0<2*p*k := Nat.mul_pos (by omega) (by omega)
    rw [Nat.mul_succ,show 2*p*k+2*p=2*p*k+p+p by omega,PairWindow.swap,
      PairWindow.subtract law _ _ (by omega) hp,PairWindow.subtract law _ _ a hp,
      PairWindow.swap]
    exact fun n => n (ih (by omega))

theorem aligned_iff (law : IsPSet L) (hp : 0<p) (hk : 0<k) :
    aligned p k ↔ E L (2*p) (4*p*k) := by
  have le := Nat.mul_le_mul_left (2*p) (show 1≤k by omega)
  rw [Nat.mul_one] at le
  rw [aligned,show 8*p*k=4*(2*p*k) by ring,show 4*p*k=2*(2*p*k) by ring,
    joint_iff law hp (by omega : p<2*p*k),and_iff_right (pair_mul law hp hk)]

theorem aligned_step (law : IsPSet L) (hp : 0<p) (hk : p<k) :
    aligned p (k+1) ↔ aligned p k := by
  rw [aligned,aligned,show 8*p*(k+1)=4*(2*p*k+2*p) by ring,
    show 8*p*k=4*(2*p*k) by ring]
  exact joint_period law hp (crosses hp hk)

theorem aligned_tail (law : IsPSet L) (hp : 0<p) (hk : p<k) :
    aligned p k ↔ E L (2*p) (4*p*(p+1)) := by
  induction k, hk using Nat.le_induction with
  | base => exact aligned_iff law hp (by omega)
  | succ k h ih => exact (aligned_step law hp h).trans ih

theorem unbounded_multiples (law : IsPSet L) (hp : 0<p) :
    (∀ n : ℕ, ∃ k>n, aligned p k) ↔ E L (2*p) (4*p*(p+1)) := by
  constructor
  · intro h
    obtain ⟨k,hk,a⟩ := h p
    exact (aligned_tail law hp hk).mp a
  · intro h n
    exact ⟨n+p+1,by omega,(aligned_tail law hp (by omega)).mpr h⟩

#print axioms aligned_iff
#print axioms aligned_tail
#print axioms unbounded_multiples
end BCert.Row12
