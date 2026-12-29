import SweepRows

/-! The one-row mark argument alone gives a rate arbitrarily close to
25/99, from below, one sample before stabilization. -/
namespace BCert.Sweep
open Window Row12 Row12.Powers Row12.Progression
variable {L : Set Pos} {k a b n M X : ℕ}

theorem portions (v : Word) (lo : a+2*n ≤ b) (fit : b < k) (start : 1≤a) :
    changes v a (2*n) + changes v b (k-1-b) ≤ changes v 1 (k-2) := by
  unfold changes
  rw [splitCost (a:=1) (l:=b-1) (h:=k-2) (by omega),
    show 1+(b-1)=b by omega,show k-2-(b-1)=k-1-b by omega,
    splitCost (a:=1) (l:=a-1) (h:=b-1) (by omega),show 1+(a-1)=a by omega]
  have := mono (c:=delta v) (a:=a) (l:=2*n) (h:=b-1-(a-1)) (by omega)
  omega

theorem combine {x y z N a b : ℕ}
    (first : M*a ≤ (11*M+1)*x) (second : M*b ≤ (3*M+1)*y)
    (len : 25*N ≤ 9*a+33*b+60) (cost : x+y ≤ z) :
    25*M*N ≤ (99*M+33)*z+60*M := by
  have full := Nat.mul_le_mul_left (99*M+33) cost
  have cover := Nat.mul_le_mul_left M len
  ring_nf at first second full cover ⊢
  omega

theorem whole (law : IsPSet L) (big : 144 ≤ k) (h : Together L k 2 M) :
    25*M*(k-2) ≤ (99*M+33)*changes (Travel.sample L k (k/3)) 1 (k-2) + 60*M := by
  let b := k-2*(k/3)
  let n := (b-4)/2
  have len : k ≤ n^2 := by
    have hi : 7≤n := by unfold n b;omega
    have lb := Nat.mul_le_mul_right n hi
    have : k≤7*n := by unfold n b;omega
    exact this.trans (by rwa [sq])
  have rest : k ≤ (k-1-b)^2 := len.trans (Nat.pow_le_pow_left (by unfold n b;omega) _)
  have lo : 4+2*n ≤ b := by unfold n b;omega
  have fit : b<k := by unfold b;omega
  have front := h.2.2 4 n (by decide) (by decide) (by omega) len
  have back := h.2.1 b (k-1-b) (by omega) (by omega) rest
  rw [suffix_cost_exact law h.1 le_rfl (by omega)] at back
  rw [show 2*M*n=M*(2*n) by ring] at front
  exact combine front back (by unfold n b;omega)
    (portions _ lo fit (by decide))

theorem sharpen {z N : ℕ} (pos : 0 < X) (large : 600*(X+1) ≤ N)
    (pay : 25*(66*X)*N ≤ (99*(66*X)+33)*z + 60*(66*X)) :
    25*X*N < (99*X+1)*z := by
  have high : 120*X < z := by
    by_contra bad
    have a := Nat.mul_le_mul_left (25*(66*X)) large
    have b := Nat.mul_le_mul_left (99*(66*X)+33) (le_of_not_gt bad)
    ring_nf at a b pay
    omega
  ring_nf at pay ⊢
  omega

theorem near (law : IsPSet L) (none : ¬Family) (X c : ℕ) (pos : 0<X) :
    ∃ p, c < p ∧ p.Prime ∧ p%2=1 ∧ ∃ m, 0 < m ∧
      ∀ t, 0<t → let k := p^(m*t+1);
                 25*X*(k-2) < (99*X+1)*changes (Travel.sample L k (k/3)) 1 (k-2) := by
  obtain ⟨p,g,hp,o,m,hm,test⟩ := powers law none 2 (66*X) (c+600*(X+1)+2)
  refine ⟨p,by omega,hp,o,m,hm,?_⟩
  intro t ht
  have big := Nat.le_self_pow (by omega : m*t+1 ≠ 0) p
  exact sharpen pos (by omega) (whole law (by omega) (test t ht))

theorem from_quarter (law : IsPSet L) (c : ℕ)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ t, 0<t ∧ let k := p^(m*t+1);
                 4*changes (Travel.sample L k (k/3)) 1 (k-2) ≤ k-2) :
    Family := by
  by_contra none
  obtain ⟨p,gt,hp,o,m,hm,rows⟩ := near law none 1 c (by decide)
  obtain ⟨t,ht,small⟩ := low p gt hp o m hm
  have bound := rows t ht
  dsimp only at small bound
  omega

#print axioms portions
#print axioms combine
#print axioms whole
#print axioms sharpen
#print axioms near
#print axioms from_quarter
end BCert.Sweep
