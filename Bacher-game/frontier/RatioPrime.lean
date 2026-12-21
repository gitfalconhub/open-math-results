import RatioSequence
import Mathlib.NumberTheory.LSeries.PrimesInAP

/- An exact extension test for prime starts. Use Dirichlet's theorem only after
   solving all simultaneous congruence conditions by the Chinese remainder theorem. -/
namespace PairWindow
variable {L : Set Pos} {r u v a b : ℕ} {S : Set ℕ}

private theorem cross_obstruction (law : IsPSet L) (hr : 0<r) (er : r%2=0)
    (pu : u.Prime) (hu : 2*r<u) (pv : v.Prime) (hv : 2*r<v) (C : CrossPairs r u v) :
    ¬(u*v ≡ 1 [MOD 2*r]) := by
  obtain ⟨x,_,y,z⟩ := C L law
  have ne : u≠v := by intro eq;subst v;exact diag law _ pu.pos x
  have ou := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) (prime_unit hr pu hu)))
  have ov := Nat.odd_iff.mp (Nat.coprime_two_right.mp
    (Nat.Coprime.of_dvd_right (dvd_mul_right _ _) (prime_unit hr pv hv)))
  exact even_ratio_test law (by decide : 0<1) hr er ou ov ((Nat.coprime_primes pu pv).mpr ne)
    (by simpa) (by simpa) (by simpa)

/-- Existence of a new prime block in the requested residue class is
    an exact local criterion. One success implies infinitely many. -/
theorem prime_extension_iff (law : IsPSet L) (hr : 0<r) (er : r%2=0)
    (T : Finset ℕ) (old : ∀ u ∈ T, u.Prime ∧ 2*r<u) :
    {v : ℕ | v.Prime ∧ 2*r<v ∧ v ≡ b [MOD 2*r] ∧ ∀ u ∈ T, CrossPairs r u v}.Infinite ↔
      b.Coprime (2*r) ∧ ∀ u ∈ T, ¬(u*b ≡ 1 [MOD 2*r]) := by
  constructor
  · intro I
    obtain ⟨v,pv,lv,V,Z⟩ := I.nonempty
    have cb : b.Coprime (2*r) := V.gcd_eq.symm.trans (prime_unit hr pv lv).gcd_eq_one
    refine ⟨cb,?_⟩
    intro u hu bad
    obtain ⟨p,l⟩ := old u hu
    exact cross_obstruction law hr er p l pv lv (Z u hu) ((V.mul_left u).trans bad)
  · rintro ⟨cb,H⟩
    obtain ⟨m,w,pm,c,P⟩ := common_progression hr er cb T
      (fun u hu => ⟨(old u hu).1,(old u hu).2,H u hu⟩)
    rw [Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨v,l,p,V⟩ := Nat.forall_exists_prime_gt_and_modEq (n+2*r) pm.ne' c
    exact ⟨v,⟨p,by omega,P v (by omega) V⟩,by omega⟩

/-- Any finite or infinite prescribed sequence of unit residue classes works
    for a sequence of sufficiently large primes iff no pair multiplies to 1. -/
theorem prime_classes_iff (law : IsPSet L) (hr : 0<r) (er : r%2=0)
    (I : Set ℕ) (a : ℕ → ℕ) :
    PrimeRealization r I a ↔ AvoidInverse r I a :=
  ⟨necessary_classes law hr er, build_classes hr er (fun T _ H c A =>
    (prime_extension_iff law hr er T H).mpr ⟨c,A⟩)⟩

private theorem finite_prescription (law : IsPSet L) (r n : ℕ) (hr : 0<r) (er : r%2=0)
    (a : ℕ → ℕ)
    (unit : ∀ i : Fin n, (a i).Coprime (2*r))
    (avoid : ∀ i j : Fin n, i<j → ¬(a i*a j ≡ 1 [MOD 2*r])) :
    PrimeRealization r (Set.Iio n) a := by
  apply (prime_classes_iff law hr er _ _).mpr
  exact ⟨fun i hi => unit ⟨i,hi⟩,fun i hi j hj lt => avoid ⟨i,hi⟩ ⟨j,hj⟩ lt⟩

/-- The finite unit class bounds at ratios 2,4,6 and 12 are attained by
    prime starts in all available unit classes simultaneously. -/
theorem sharp_unit_caps (law : IsPSet L) :
    PrimeRealization 2 (Set.Iio 2) (fun i => 2*i+1) ∧
    PrimeRealization 4 (Set.Iio 4) (fun i => 2*i+1) ∧
    PrimeRealization 6 (Set.Iio 4) (fun i => 3*i+1+i%2) ∧
    PrimeRealization 12 (Set.Iio 8) (fun i => 3*i+1+i%2) := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply finite_prescription law <;> decide

/-- A prime u in the chosen class starts a block if both u and ru are present. -/
def PrimeStart (S : Set ℕ) (r a u : ℕ) : Prop :=
  u.Prime ∧ u ≡ a [MOD 2*r] ∧ u ∈ S ∧ r*u ∈ S

/-- Two prime starts in one class already require the full arithmetic condition. -/
theorem prime_class_necessary (law : IsPSet L) (P : PairwiseP S L) (hr : 1<r)
    {u v : ℕ} (U : PrimeStart S r a u) (V : PrimeStart S r a v) (ne : u≠v) :
    r%2=0 ∧ a.Coprime (2*r) ∧ ¬(a*a ≡ 1 [MOD 2*r]) := by
  obtain ⟨pu,A,x,x'⟩ := U
  obtain ⟨pv,B,y,y'⟩ := V
  have g := (Nat.coprime_primes pu pv).mpr ne
  have d : a.gcd (2*r) ∣ u := by rw [← A.gcd_eq];exact Nat.gcd_dvd_left _ _
  have f : a.gcd (2*r) ∣ v := by rw [← B.gcd_eq];exact Nat.gcd_dvd_left _ _
  have ca : a.Coprime (2*r) := by
    have h := Nat.dvd_gcd d f
    rw [g.gcd_eq_one] at h
    exact Nat.eq_one_of_dvd_one h
  have l := Nat.mul_lt_mul_of_pos_right hr pu.pos
  rw [one_mul] at l
  have er := (scaled_pair law pu.pos (by omega : 0<r)).mp (P _ x _ x' l.ne)
  refine ⟨er,ca,?_⟩
  have su : RatioStart S 1 r u := ⟨A.gcd_eq.trans ca.gcd_eq_one,by simpa,by simpa⟩
  have sv : RatioStart S 1 r v := ⟨B.gcd_eq.trans ca.gcd_eq_one,by simpa,by simpa⟩
  have h := normalized_ratio_test law P (by decide : 0<1) (by omega) er su sv ne
  rw [g.gcd_eq_one,Nat.div_one,Nat.div_one] at h
  exact fun t => h ((A.mul B).trans t)

/-- A prime realization in one repeated residue class, simultaneously for
    all game kernels. No cutoff on the number of blocks is imposed. -/
theorem prime_class_exists (law : IsPSet L) (hr : 0<r) (er : r%2=0) (ca : a.Coprime (2*r))
    (bad : ¬(a*a ≡ 1 [MOD 2*r])) :
    ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ (∀ K : Set Pos, IsPSet K → PairwiseP S K) ∧
      {u | PrimeStart S r a u}.Infinite := by
  have ok : AvoidInverse r Set.univ (fun _ => a) :=
    ⟨fun _ _ => ca,fun _ _ _ _ _ => bad⟩
  obtain ⟨f,mono,P,H⟩ := (prime_classes_iff law hr er _ _).mpr ok
  have strict : StrictMono f := fun _ _ h => mono (Set.mem_univ _) (Set.mem_univ _) h
  refine ⟨Blocks r Set.univ f,?_,H,?_⟩
  · rintro _ (⟨i,ii,rfl⟩|⟨i,ii,rfl⟩)
    · exact (P i ii).1.pos
    · exact Nat.mul_pos hr (P i ii).1.pos
  · apply (Set.infinite_range_of_injective strict.injective).mono
    rintro _ ⟨i,rfl⟩
    have m := Set.mem_univ i
    exact ⟨(P i m).1,(P i m).2.2,Or.inl ⟨i,m,rfl⟩,Or.inr ⟨i,m,rfl⟩⟩

#print axioms prime_extension_iff
#print axioms prime_classes_iff
#print axioms sharp_unit_caps
/-- Complete classification for every multiplier r>1 and residue a. -/
theorem prime_ratio_class_iff (law : IsPSet L) (hr : 1<r) :
    (∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ PairwiseP S L ∧ {u | PrimeStart S r a u}.Infinite) ↔
      r%2=0 ∧ a.Coprime (2*r) ∧ ¬(a*a ≡ 1 [MOD 2*r]) := by
  constructor
  · rintro ⟨S,_,P,I⟩
    by_contra h
    apply I
    apply Set.Subsingleton.finite
    intro u U v V
    by_contra ne
    exact h (prime_class_necessary law P hr U V ne)
  · rintro ⟨er,ca,bad⟩
    obtain ⟨S,pos,P,I⟩ := prime_class_exists law (by omega) er ca bad
    exact ⟨S,pos,P L law,I⟩

#print axioms prime_class_necessary
#print axioms prime_class_exists
#print axioms prime_ratio_class_iff
end PairWindow
