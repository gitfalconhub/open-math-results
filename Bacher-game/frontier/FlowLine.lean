import FlowOctet

/-!
An arbitrarily long interval with at least three quarters of its
answers changing in the earlier word, on an entire reduced progression.
-/
namespace BCert.Row12.Neighbors
open Window Progression
variable {L : Set Pos} {n k N : ℕ}

theorem line (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ t : Path, ∀ n, t.has n → Align n N ∧ Dry L n := by
  obtain ⟨t,h⟩ := progress law none (2*(3*N+6).factorial) (3*N+100)
    (Nat.mul_pos (by decide) (Nat.factorial_pos _)) (dvd_mul_right _ _)
  refine ⟨t,fun n mem => ?_⟩
  obtain ⟨big,dv,dry⟩ := h n mem
  exact ⟨⟨big,fun j lo hi =>
    dvd_trans (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial lo hi)) dv⟩,dry⟩

theorem progression (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ b M c : ℕ, 0 < M ∧ b.Coprime M ∧
      ∀ k, c < k → k ≡ b [MOD M] → k%12=11 ∧ Tracks L k N := by
  obtain ⟨s,ready⟩ := line law none N
  have odd : (2*s.a+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  refine ⟨2*s.a+1,2*s.m,2*s.a+1+2*s.cut,Nat.mul_pos (by decide) s.pos,
    Nat.Coprime.mul_right odd s.right,?_⟩
  intro k gt eq
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : 2*s.a+1 ≤ k)).mp eq.symm
  have shape : k=2*(s.a+s.m*j)+1 := by rw [hj];ring
  have mem : s.has (s.a+s.m*j) :=
    ⟨by omega,Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
  obtain ⟨a,dry⟩ := ready _ mem
  rw [shape]
  exact ⟨by have := a.six;omega,tracks law dry a⟩

theorem primes (law : IsPSet L) (none : ¬Family) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%12=11 ∧
      ∀ j : ℕ, Tracks L (p^(d*j+1)) N := by
  obtain ⟨b,M,c,pos,unit,h⟩ := progression law none N
  refine ⟨M.totient,Nat.totient_pos.mpr pos,fun u => ?_⟩
  obtain ⟨p,gt,hp,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (c+u) pos.ne' unit
  have up : p.Coprime M := eq.gcd_eq.trans unit
  have all (j : ℕ) : Tracks L (p^(M.totient*j+1)) N := by
    have pp : p≤p^(M.totient*j+1) := Nat.le_self_pow (by omega) _
    have e := ((Nat.ModEq.pow_totient up).pow j).mul_right p
    rw [← pow_mul,one_pow,one_mul,← pow_succ] at e
    exact (h _ (by omega) (e.trans eq)).2
  refine ⟨p,by omega,hp,?_,all⟩
  exact (h p (by omega) eq).1

/-- The fixed interval starts at ordinary site 21. No cyclic edge is used. -/
theorem threeQuarters (law : IsPSet L) (none : ¬Family) (m : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ u : ℕ, ∃ p : ℕ, u < p ∧ p.Prime ∧ p%12=11 ∧
      ∀ j : ℕ, let k := p^(d*j+1);
        21+8*m<k ∧ 6*m ≤ changes (Travel.sample L k (k/3)) 21 (8*m) := by
  obtain ⟨d,pd,ps⟩ := primes law none (21+8*m)
  refine ⟨d,pd,fun u => ?_⟩
  obtain ⟨p,gt,hp,mod,good⟩ := ps u
  refine ⟨p,gt,hp,mod,fun j => ?_⟩
  have tr := good j
  exact ⟨by have := tr.high;omega,tr.repeat law (by decide) le_rfl (by decide)⟩

theorem family_if_short (law : IsPSet L) (m u : ℕ)
    (cap : ∀ p, u < p → p.Prime → p%12=11 →
      changes (Travel.sample L p (p/3)) 21 (8*m) < 6*m) : Family := by
  by_contra none
  obtain ⟨_,_,find⟩ := threeQuarters law none m
  obtain ⟨p,gt,hp,mod,good⟩ := find u
  have h := (good 0).2
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  exact (not_lt.mpr h) (cap p gt hp mod)

#print axioms line
#print axioms progression
#print axioms primes
#print axioms threeQuarters
#print axioms family_if_short
end BCert.Row12.Neighbors
