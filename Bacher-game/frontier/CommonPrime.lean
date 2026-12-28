import MirrorRows
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
A common prime partner for every finite system of pairwise coprime
indices with unit hits. Dirichlet's theorem is used only after all
congruence conditions have been merged.
-/
namespace BCert.Row12.UnitRows
open Progression
variable {L : Set Pos} {d k r : ℕ}

/-- A reduced odd course always contains arbitrarily large primes. -/
theorem Course.primes (s : Course) (b : ℕ) : ∃ p > b, p.Prime ∧ s.has p := by
  obtain ⟨p,gt,h,c⟩ := Nat.forall_exists_prime_gt_and_modEq (s.cut+b+2)
    s.positive.ne' s.unit
  exact ⟨p,by omega,h,by omega,Nat.odd_iff.mp (h.odd_of_ne_two (by omega)),c⟩

/-- The old indices need not themselves lie in the same course. -/
private theorem includeOne (law : IsPSet L) (pd : 0<d) (s : Course) (hk : 0<k)
    (ok : k%2=1) (cop : k.Coprime s.m) (h : Hit L d k) :
    ∃ t : Course, t.finer s ∧ t.m=s.m*k ∧ ∀ y, t.has y → k<y ∧ y.Coprime k ∧
      Good (members [4*(d*y),4*(d*k),2,1]) := by
  obtain ⟨r,pr,odd,u,both⟩ := h
  obtain ⟨z,hz,he⟩ := Nat.chineseRemainder cop.symm s.a r
  have unit : z.Coprime (s.m*k) :=
    Nat.Coprime.mul_right (hz.gcd_eq.trans s.unit) (he.gcd_eq.trans u)
  let t : Course := ⟨s.m*k,z,s.cut+spot d k r,Nat.mul_pos s.positive hk,
    by rw [Nat.mul_mod,s.odd,ok],unit⟩
  refine ⟨t,⟨dvd_mul_right _ _,hz,by change s.cut ≤ s.cut+spot d k r;omega⟩,rfl,?_⟩
  rintro y ⟨big,oy,ey⟩
  change s.cut+spot d k r<y at big
  have same : y ≡ r [MOD k] := (Nat.ModEq.of_mul_left s.m ey).trans he
  have both2 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ok)
  have eq : y ≡ r [MOD 2*k] :=
    (Nat.modEq_and_modEq_iff_modEq_mul both2).mp ⟨oy.trans odd.symm,same⟩
  have := spot_big (r:=r) pd hk
  exact ⟨by omega,same.gcd_eq.trans u,carry pd hk (by omega) eq ((test law pd hk pr).mpr both)⟩

theorem commonCourse (law : IsPSet L) (pd : 0<d) (K : Finset ℕ)
    (units : ∀ i∈K, ∀ j∈K, i≠j → Nat.Coprime i j)
    (hits : ∀ k∈K, k%2=1 ∧ Hit L d k) :
    ∃ s : Course, (∀ v : ℕ, (∀ k∈K, v.Coprime k) → v.Coprime s.m) ∧
      ∀ y, s.has y → ∀ k∈K, k<y ∧ y.Coprime k ∧
        Good (members [4*(d*y),4*(d*k),2,1]) := by
  classical
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨⟨1,1,0,by decide,by decide,by decide⟩,
      fun v _ => Nat.coprime_one_right v,by simp⟩
  | @insert k K out ih =>
    have prior : ∀ j∈K, j ∈ insert k K := fun _ hj => Finset.mem_insert_of_mem hj
    obtain ⟨s,sm,old⟩ := ih
      (fun i hi j hj => units i (prior i hi) j (prior j hj))
      (fun i hi => hits i (prior i hi))
    have mem : k ∈ insert k K := Finset.mem_insert_self _ _
    have cop := sm k (fun j hj => units k mem j (prior j hj) (by rintro rfl;contradiction))
    obtain ⟨odd,h⟩ := hits k mem
    obtain ⟨t,ts,eq,new⟩ := includeOne law pd s (by omega) odd cop h
    refine ⟨t,?_,?_⟩
    · intro v all
      rw [eq]
      exact Nat.Coprime.mul_right (sm v (fun j hj => all j (prior j hj))) (all k mem)
    intro y hy i hi
    rcases Finset.mem_insert.mp hi with e|m
    · subst i
      exact new y hy
    exact old y (Course.inheritIndex ts hy) i m

/-- One prime q passes all the requested pair tests at once. The
    conclusion concerns separate four-element sets, not their union. -/
theorem commonPrime (law : IsPSet L) (pd : 0<d) (K : Finset ℕ)
    (units : ∀ i∈K, ∀ j∈K, i≠j → Nat.Coprime i j)
    (hits : ∀ k∈K, k%2=1 ∧ Hit L d k) (b : ℕ) :
    ∃ q > b, q.Prime ∧ ∀ k∈K, k<q ∧
      Good (members [4*(d*q),4*(d*k),2,1]) := by
  obtain ⟨s,_,links⟩ := commonCourse law pd K units hits
  obtain ⟨q,lo,prime,hq⟩ := s.primes b
  exact ⟨q,lo,prime,fun k hk => ⟨(links q hq k hk).1,(links q hq k hk).2.2⟩⟩

/-- A condition on late rows at primes alone suffices. -/
theorem primeLadder (law : IsPSet L) (pd : 0<d) (b : ℕ)
    (h : ∀ p, b<p → p.Prime → Hit L d p) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, b<f i ∧ (f i).Prime) ∧
      ∀ i j, i<j → Good (members [4*(d*f j),4*(d*f i),2,1]) := by
  let start : Course := ⟨1,1,b,by decide,by decide,by decide⟩
  have ok : Ladder Nat.Prime start d := by
    apply build law pd
    intro t sub
    obtain ⟨p,gt,prime,hp⟩ := t.primes b
    exact ⟨p,hp,prime,h p gt prime⟩
  obtain ⟨f,inc,all,links⟩ := ok
  exact ⟨f,inc,fun i => ⟨(all i).1.1,(all i).2⟩,fun i j ij => (links i j ij).2⟩

#print axioms Course.primes
#print axioms commonCourse
#print axioms commonPrime
#print axioms primeLadder
end BCert.Row12.UnitRows
