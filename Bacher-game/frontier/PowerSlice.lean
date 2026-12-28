import PowerWindow

/-!
A second order of quantifiers. The exponent may be chosen before the
lower bound on the prime. The same bad progression would work for all
the indicated exponents, with a threshold allowed to depend on d.
-/
namespace BCert.Row12.Powers
open BCert.Window Progression UnitRows
variable {L : Set Pos} {k w : ℕ}

/-- All prime bases on one progression, at every allowed exponent.
    In particular the progression need not depend on d. -/
theorem slice (law : IsPSet L) (none : ¬Family) (s : UnitRows.Course) :
    ∃ t : UnitRows.Course, t.finer s ∧
    ∀ d, 0 < d → t.m.totient ∣ d → ∃ b : ℕ, ∀ p, b < p → p.Prime → t.has p →
      Dense L (p^(d+1)) (p^3) := by
  obtain ⟨t,sub,absent⟩ := emptyCourse none s
  refine ⟨t,sub,?_⟩
  intro d pos dv
  refine ⟨2*d+4+BCert.Box.barrier d 4,?_⟩
  intro p big hp mem
  have keep := retained (d:=1) t mem dv
  rw [Nat.mul_one] at keep
  have h := primePower (j:=1) law hp mem.2.1 pos (by decide) (by omega) (by omega)
  rw [Nat.one_mul] at h
  exact h (absent _ keep)

/-- A constant stretch of w sites in the ordinary observation. -/
def Flat (L : Set Pos) (k w : ℕ) :=
  ∃ a, 1 ≤ a ∧ a+w ≤ k ∧
    ∀ r, a≤r → r<a+w → (Ends.atHeap L k r ↔ Ends.atHeap L k a)

theorem separated (dense : Dense L k w) : ¬Flat L k w := by
  rintro ⟨a,ha,fit,flat⟩
  have h : a+w ≤ 1+(k-2)+1 := by omega
  obtain ⟨⟨x,xl,xr,v⟩,⟨y,yl,yr,n⟩⟩ := dense.1 a ha h
  exact n ((flat y yl yr).mpr ((flat x xl xr).mp v))

/-- It is enough to find one positive multiple d of each M with the
    following property: every sufficiently large odd prime base gives
    p^3 equal consecutive answers at row p^(d+1). -/
theorem family_of_cubes (law : IsPSet L)
    (runs : ∀ M : ℕ, 0 < M → ∃ d, 0 < d ∧ M ∣ d ∧
      ∃ b : ℕ, ∀ p, b < p → p.Prime → p%2=1 → Flat L (p^(d+1)) (p^3)) :
    Family := by
  by_contra none
  obtain ⟨t,_,bad⟩ := slice law none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨d,pos,dv,b,ok⟩ := runs t.m.totient (Nat.totient_pos.mpr t.positive)
  obtain ⟨c,fail⟩ := bad d pos dv
  obtain ⟨p,gt,hp,mem⟩ := t.primes (b+c)
  exact separated (fail p (by omega) hp mem) (ok p (by omega) hp mem.2.1)

#print axioms slice
#print axioms separated
#print axioms family_of_cubes
end BCert.Row12.Powers
