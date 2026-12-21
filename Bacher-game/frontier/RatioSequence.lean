import RatioProgression

/- Pass from the simultaneous extension criterion to arbitrarily prescribed
   finite or infinite lists of residue classes, using primitive recursion. -/
namespace PairWindow
variable {L : Set Pos} {r : ℕ} {I : Set ℕ} {a f : ℕ → ℕ}

/-- The union of the prescribed blocks for the indices in I. -/
def Blocks (r : ℕ) (I : Set ℕ) (f : ℕ → ℕ) : Set ℕ :=
  (f '' I) ∪ ((fun i => r*f i) '' I)

/-- Local compatibility of the requested residue classes. -/
def AvoidInverse (r : ℕ) (I : Set ℕ) (a : ℕ → ℕ) : Prop :=
  (∀ i ∈ I, (a i).Coprime (2*r)) ∧
  ∀ i ∈ I, ∀ j ∈ I, i<j → ¬(a i*a j ≡ 1 [MOD 2*r])

/-- All starts are primes greater than the modulus. One choice of the primes
    has to pass all pair tests in every game kernel. -/
def PrimeRealization (r : ℕ) (I : Set ℕ) (a : ℕ → ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMonoOn f I ∧
    (∀ i ∈ I, (f i).Prime ∧ 2*r<f i ∧ f i ≡ a i [MOD 2*r]) ∧
    ∀ L : Set Pos, IsPSet L → PairwiseP (Blocks r I f) L

theorem necessary_classes (law : IsPSet L) (hr : 0<r) (er : r%2=0)
    (h : PrimeRealization r I a) : AvoidInverse r I a := by
  obtain ⟨f,mono,F,H⟩ := h
  constructor
  · intro i hi
    obtain ⟨p,l,E⟩ := F i hi
    exact E.gcd_eq.symm.trans (prime_unit hr p l).gcd_eq_one
  intro i hi j hj ij bad
  have start (n : ℕ) (hn : n ∈ I) : RatioStart (Blocks r I f) 1 r (f n) := by
    obtain ⟨p,l,_⟩ := F n hn
    refine ⟨prime_unit hr p l,?_,?_⟩
    · rw [one_mul];exact Or.inl ⟨n,hn,rfl⟩
    · rw [one_mul];exact Or.inr ⟨n,hn,rfl⟩
  have ne := (mono hi hj ij).ne
  have g := (Nat.coprime_primes (F i hi).1 (F j hj).1).mpr ne
  have h := normalized_ratio_test law (H L law) (by decide : 0<1) hr er (start i hi) (start j hj) ne
  rw [g.gcd_eq_one,Nat.div_one,Nat.div_one] at h
  exact h (((F i hi).2.2.mul (F j hj).2.2).trans bad)

private theorem glue_pairs (hr : 0<r) (er : r%2=0) (pos : ∀ i ∈ I, 0<f i)
    (H : ∀ j ∈ I, ∀ i ∈ I, i<j → CrossPairs r (f i) (f j))
    (law : IsPSet L) : PairwiseP (Blocks r I f) L := by
  have hi (i : ℕ) (ii : i ∈ I) (j : ℕ) (jj : j ∈ I) (ij : i≠j) :
      pair (f i) (f j) ∈ L ∧ pair (r*f i) (r*f j) ∈ L ∧
        pair (f i) (r*f j) ∈ L ∧ pair (f j) (r*f i) ∈ L := by
    rcases lt_or_gt_of_ne ij with l|l
    · exact H j jj i ii l L law
    obtain ⟨p,q,s,t⟩ := H i ii j jj l L law
    exact ⟨by rw [swap];exact p,by rw [swap];exact q,t,s⟩
  have cross (i : ℕ) (ii : i ∈ I) (j : ℕ) (jj : j ∈ I) : pair (f i) (r*f j) ∈ L := by
    by_cases eq : i=j
    · subst j;exact (scaled_pair law (pos i ii) hr).mpr er
    exact (hi i ii j jj eq).2.2.1
  rintro _ (⟨i,ii,rfl⟩|⟨i,ii,rfl⟩) _ (⟨j,jj,rfl⟩|⟨j,jj,rfl⟩) ne
  · exact (hi i ii j jj (fun h => ne (by rw [h]))).1
  · exact cross i ii j jj
  · rw [swap];exact cross j jj i ii
  · exact (hi i ii j jj (fun h => ne (by rw [h]))).2.1

/-- A single-step extension principle suffices even for an infinite sequence. -/
theorem build_classes (hr : 0<r) (er : r%2=0)
    (step : ∀ (T : Finset ℕ) (b : ℕ), (∀ u ∈ T, u.Prime ∧ 2*r<u) →
      b.Coprime (2*r) → (∀ u ∈ T, ¬(u*b ≡ 1 [MOD 2*r])) →
      {v : ℕ | v.Prime ∧ 2*r<v ∧ v ≡ b [MOD 2*r] ∧ ∀ u ∈ T, CrossPairs r u v}.Infinite)
    (ok : AvoidInverse r I a) : PrimeRealization r I a := by
  classical
  let fits (n : ℕ) (g : ∀ i : ℕ, i<n → ℕ) (v : ℕ) : Prop :=
    v.Prime ∧ 2*r<v ∧ v ≡ a n [MOD 2*r] ∧
      ∀ i ∈ I, ∀ h : i<n, g i h<v ∧ CrossPairs r (g i h) v
  let pick (n : ℕ) (g : ∀ i : ℕ, i<n → ℕ) := Classical.epsilon (fits n g)
  let f := Nat.strongRec (motive := fun _ => ℕ) pick
  have target (n : ℕ) (hn : n∈I) : fits n (fun i _ => f i) (f n) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have eq : f n = pick n (fun i _ => f i) := Nat.strongRec_eq pick n
      rw [eq]
      apply Classical.epsilon_spec
      let T := ((Finset.range n).filter (fun i => i∈I)).image f
      have tt (u : ℕ) (hu : u∈T) : u.Prime ∧ 2*r<u ∧ ¬(u*a n ≡ 1 [MOD 2*r]) := by
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨l,m⟩ := Finset.mem_filter.mp hi
        have lt := Finset.mem_range.mp l
        obtain ⟨p,b,c,_⟩ := ih i lt m
        exact ⟨p,b,fun z => ok.2 i m n hn lt ((c.symm.mul_right _).trans z)⟩
      have many := step T (a n) (fun u hu => ⟨(tt u hu).1,(tt u hu).2.1⟩) (ok.1 n hn)
        (fun u hu => (tt u hu).2.2)
      obtain ⟨v,⟨p,b,c,z⟩,gt⟩ := many.exists_gt (T.sup id)
      refine ⟨v,p,b,c,?_⟩
      intro i ii lt
      have it : f i ∈ T := Finset.mem_image_of_mem f
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,ii⟩)
      exact ⟨lt_of_le_of_lt (Finset.le_sup (f:=id) it) gt,z (f i) it⟩
  refine ⟨f,?_,?_,?_⟩
  · intro i ii j jj ij
    exact ((target j jj).2.2.2 i ii ij).1
  · intro i ii
    have h := target i ii
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  · intro L law
    exact glue_pairs hr er (fun i ii => (target i ii).1.pos)
      (fun j jj i ii ij => ((target j jj).2.2.2 i ii ij).2) law

#print axioms necessary_classes
#print axioms build_classes
end PairWindow
