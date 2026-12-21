import PairWindow
import Mathlib.Data.Nat.GCD.Basic

/- Two doubled pairs in Bacher's game. See PairWindow for the determinant
   criterion, move definitions, and attribution. Only three cross pairs enter. -/
namespace PairWindow

variable {L : Set Pos}

private theorem primitive_of {u v : ℕ} (g : Nat.Coprime u v) : primitive u v := by
  intro c h k
  have H := Nat.dvd_gcd h k
  rw [g.gcd_eq_one] at H
  exact Nat.eq_one_of_dvd_one H

private theorem odd_two {u : ℕ} (h : u%2=1) : Nat.Coprime 2 u := by
  show Nat.gcd 2 u = 1
  rw [Nat.gcd_rec, h]
  simp

private theorem lift_residue {a x u m n : ℕ} (odd : u%2=1) (ha : 0 < a)
    (lt : a<u) (le : x≤2*u) (ev : x%2=0) (eq : x + m*u = a + n*u) :
    (a%2=0 → x=a) ∧ (a%2=1 → x=a+u) := by
  by_cases y : n≤m
  · by_cases z : n=m
    · subst n; omega
    have H := Nat.mul_le_mul_right u (show n+1 ≤ m by omega)
    rw [Nat.add_mul,one_mul] at H
    omega
  by_cases z : n=m+1
  · rw [z,Nat.add_mul,one_mul] at eq
    omega
  have H := Nat.mul_le_mul_right u (show m+2≤n by omega)
  rw [Nat.add_mul] at H
  omega

private theorem primitive_blocks (law : IsPSet L) {k u v : ℕ} (hk : 0 < k)
    (ou : u%2=1) (ov : v%2=1) (g : Nat.Coprime u v)
    (p : pair (k*u) (k*v) ∈ L) (q : pair (k*u) (k*(2*v)) ∈ L)
    (r : pair (k*(2*u)) (k*v) ∈ L) : u%4 ≠ v%4 := by
  obtain ⟨a,b,ha,hb,A,fa⟩ := certificate law k hk u v (by omega) (by omega) (primitive_of g)
  obtain ⟨c,e,hc,_,C,fc⟩ := certificate law k hk u (2*v) (by omega) (by omega)
    (primitive_of ((odd_two ou).symm.mul_right g))
  obtain ⟨f,d,_,hd,D,fd⟩ := certificate law k hk (2*u) v (by omega) (by omega)
    (primitive_of ((odd_two ov).mul_left g))
  have ae : a%2=0 := by simpa [flag,ou,ov] using fa.mp p
  have co : c%2=1 := by simpa [flag,ou] using fc.mp q
  have de : d%2=0 := by simpa [flag] using fd.mp r
  have bo : b%2=1 := by
    have H := congrArg (· % 2) A
    rw [Nat.mul_mod, Nat.add_mod (b*u), Nat.mul_mod b u, ae, ou] at H
    simp at H
    omega
  have ap : 0<a := by
    by_contra z
    simp [show a=0 by omega] at A
  have E : 2*c + (2*c*b)*u = a + (a*e)*u := by
    calc
      _ = 2*c*(b*u+1) := by ring
      _ = 2*c*(a*v) := by rw [A]
      _ = a*(c*(2*v)) := by ring
      _ = _ := by rw [C]; ring
  have F : 2*d + (b*f)*v = b + (2*d*a)*v := by
    calc
      _ = 2*d + b*(f*v) := by ring
      _ = 2*d + b*(d*(2*u)+1) := by rw [D]
      _ = b + 2*d*(b*u+1) := by ring
      _ = _ := by rw [← A]; ring
  have h1 := (lift_residue ou ap (by omega) (by omega) (by omega) E).1 ae
  have h2 := (lift_residue ov (by omega) hb (by omega) (by omega) F).2 bo
  intro same
  have H := congrArg (· % 4) A
  rw [Nat.mul_mod, Nat.add_mod (b*u), Nat.mul_mod b u, same, show a%4=2 by omega] at H
  rcases show v%4=1 ∨ v%4=3 by omega with z|z <;> rw [z] at H <;> omega

private theorem odd_factor {s t : ℕ} (h : (s*t)%2=1) : s%2=1 ∧ t%2=1 := by
  rw [Nat.mul_mod] at h
  by_cases z : s%2=0
  · simp [z] at h
  rw [show s%2=1 by omega, one_mul] at h
  omega

/-- Common factors are allowed, including any common power of two. -/
theorem double_residue (law : IsPSet L) {k u v : ℕ} (hk : 0 < k)
    (ou : u%2=1) (ov : v%2=1)
    (p : pair (k*u) (k*v) ∈ L) (q : pair (k*u) (k*(2*v)) ∈ L)
    (r : pair (k*(2*u)) (k*v) ∈ L) : u%4 ≠ v%4 := by
  let g := Nat.gcd u v
  let x := u/g
  let y := v/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left v (by omega)
  have ex : g*x=u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have ey : g*y=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  obtain ⟨og,ox⟩ := odd_factor (show (g*x)%2=1 by rw [ex,ou])
  have oy := (odd_factor (show (g*y)%2=1 by rw [ey,ov])).2
  have H := primitive_blocks law (Nat.mul_pos hk hg) ox oy (Nat.coprime_div_gcd_div_gcd hg)
    (by rw [Nat.mul_assoc, Nat.mul_assoc k g y, ex, ey]; exact p)
    (by rw [Nat.mul_assoc, ex, Nat.mul_assoc, Nat.mul_left_comm g 2, ey]; exact q)
    (by rw [Nat.mul_assoc, Nat.mul_left_comm g 2, ex, Nat.mul_assoc, ey]; exact r)
  intro same
  rw [← ex, ← ey, Nat.mul_mod, Nat.mul_mod g y] at same
  rcases show g%4=1 ∨ g%4=3 by omega with z|z <;> rw [z] at same <;> omega

def PairwiseP (S : Set ℕ) (L : Set Pos) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → pair x y ∈ L

def Block (S : Set ℕ) (k u : ℕ) : Prop :=
  u%2=1 ∧ k*u ∈ S ∧ k*(2*u) ∈ S

variable {S : Set ℕ} {k u v w : ℕ}

theorem block_injective (law : IsPSet L) (good : PairwiseP S L) (hk : 0<k)
    (hu : Block S k u) (hv : Block S k v) (same : u%4=v%4) : u=v := by
  obtain ⟨ou,pu,du⟩ := hu
  obtain ⟨ov,pv,dv⟩ := hv
  have inj : ∀ a b : ℕ, a≠b → k*a ≠ k*b := fun _ _ ne eq => ne (Nat.eq_of_mul_eq_mul_left hk eq)
  by_contra ne
  exact double_residue law hk ou ov (good _ pu _ pv (inj _ _ ne))
    (good _ pu _ dv (inj _ _ (by omega))) (good _ du _ pv (inj _ _ (by omega))) same

/-- At any fixed positive scale k, there are at most two odd starts u
    with both k*u and 2*k*u in a set passing the two-pile tests. -/
theorem at_most_two_blocks (law : IsPSet L) (good : PairwiseP S L) (hk : 0<k)
    (hu : Block S k u) (hv : Block S k v) (hw : Block S k w) :
    u=v ∨ u=w ∨ v=w := by
  have ou := hu.1
  have ov := hv.1
  have ow := hw.1
  rcases show u%4=v%4 ∨ u%4=w%4 ∨ v%4=w%4 by omega with h|h|h
  · exact Or.inl (block_injective law good hk hu hv h)
  · exact Or.inr (Or.inl (block_injective law good hk hu hw h))
  · exact Or.inr (Or.inr (block_injective law good hk hv hw h))

/-- Pair tests alone cannot improve the bound from two to one. -/
theorem sharp_pairs (law : IsPSet L) : PairwiseP {3,5,6,10} L ∧
    Block {3,5,6,10} 1 3 ∧ Block {3,5,6,10} 1 5 := by
  have p3_5 : pair 3 5 ∈ L := by
    rw [swap 3 5,
      subtract law 2 3 (by decide) (by decide),
      swap 2 3,
      subtract law 1 2 (by decide) (by decide),
      swap 1 2,
      subtract law 1 1 (by decide) (by decide)]
    simp [diag law 1 (by decide)]
  have p3_6 : pair 3 6 ∈ L := by
    rw [swap 3 6,
      subtract law 3 3 (by decide) (by decide)]
    simp [diag law 3 (by decide)]
  have p3_10 : pair 3 10 ∈ L := by
    rw [swap 3 10,
      subtract law 7 3 (by decide) (by decide),
      subtract law 4 3 (by decide) (by decide),
      subtract law 1 3 (by decide) (by decide),
      swap 1 3,
      subtract law 2 1 (by decide) (by decide),
      subtract law 1 1 (by decide) (by decide)]
    simp [diag law 1 (by decide)]
  have p5_6 : pair 5 6 ∈ L := by
    rw [swap 5 6,
      subtract law 1 5 (by decide) (by decide),
      swap 1 5,
      subtract law 4 1 (by decide) (by decide),
      subtract law 3 1 (by decide) (by decide),
      subtract law 2 1 (by decide) (by decide),
      subtract law 1 1 (by decide) (by decide)]
    simp [diag law 1 (by decide)]
  have p5_10 : pair 5 10 ∈ L := by
    rw [swap 5 10,
      subtract law 5 5 (by decide) (by decide)]
    simp [diag law 5 (by decide)]
  have p6_10 : pair 6 10 ∈ L := by
    rw [swap 6 10,
      subtract law 4 6 (by decide) (by decide),
      swap 4 6,
      subtract law 2 4 (by decide) (by decide),
      swap 2 4,
      subtract law 2 2 (by decide) (by decide)]
    simp [diag law 2 (by decide)]
  refine ⟨?_, by simp [Block]⟩
  intro x hx y hy ne
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | assumption | rw [swap]; assumption

#print axioms double_residue
#print axioms at_most_two_blocks
#print axioms sharp_pairs
end PairWindow
