import RatioPass

/- An infinite CRT construction in Roland Bacher's game. It addresses all
   two-pile tests at once. No claim is made here about three or more piles. -/
namespace PairWindow
variable {L : Set Pos} {r a e m : ℕ}

/-- An increasing sequence in a fixed progression, for which e times
    every later term is 1 modulo every earlier term. -/
private theorem crt_chain (he : 0<e) (hm : 0<m) (ca : a.Coprime m) (em : e∣m) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, e<f i) ∧ (∀ i, f i ≡ a [MOD m]) ∧
      ∀ i j, i<j → e*f j ≡ 1 [MOD f i] := by
  let State := {p : ℕ // 0<p ∧ p.Coprime m}
  have step (p : State) : ∃ z : ℕ,
      p.val < z ∧ e<z ∧ z ≡ a [MOD m] ∧ e*z ≡ 1 [MOD p.val] := by
    obtain ⟨b,hb⟩ := get_inverse (Nat.Coprime.of_dvd_left em p.property.2.symm)
    obtain ⟨w,hw,hb'⟩ := Nat.chineseRemainder p.property.2.symm a b
    let z := w+m*p.val*(e+2)
    have gt : e+p.val < z := by
      have k := Nat.mul_le_mul_right p.val (show 1≤m by omega)
      rw [one_mul] at k
      have j := Nat.mul_le_mul_right (e+2) (show 1≤m*p.val from Nat.mul_pos hm p.property.1)
      have kp := Nat.mul_le_mul_right e (show 1≤m*p.val from Nat.mul_pos hm p.property.1)
      rw [one_mul] at kp
      unfold z
      rw [Nat.mul_add, Nat.mul_two]
      have := p.property.1
      omega
    have Z : z ≡ w [MOD m*p.val] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
    exact ⟨z,by omega,by omega,(Z.of_mul_right _).trans hw,
      (((Z.of_mul_left _).trans hb').mul_left e).trans hb⟩
  let v := fun p : State => Classical.choose (step p)
  have Hv (p : State) : p.val < v p ∧ e<v p ∧ v p ≡ a [MOD m] ∧ e*v p ≡ 1 [MOD p.val] :=
    Classical.choose_spec (step p)
  have cg (p : State) : (v p).Coprime m := (Hv p).2.2.1.gcd_eq.trans ca.gcd_eq_one
  let advance (p : State) : State :=
    ⟨p.val*v p,Nat.mul_pos p.property.1 (lt_trans he (Hv p).2.1),p.property.2.mul_left (cg p)⟩
  let P : ℕ → State := Nat.rec (motive := fun _ => State)
    ⟨1,by decide,Nat.coprime_one_left _⟩ (fun _ p => advance p)
  let f := fun i => v (P i)
  have hp (i : ℕ) : (P (i+1)).val = (P i).val*f i := rfl
  have dv (i j : ℕ) (ij : i<j) : f i ∣ (P j).val := by
    induction j, ij using Nat.le_induction with
    | base => rw [hp];exact dvd_mul_left _ _
    | succ j _ ih => rw [hp];exact dvd_mul_of_dvd_left ih _
  refine ⟨f,?_,fun i => (Hv (P i)).2.1,fun i => (Hv (P i)).2.2.1,
    fun i j ij => (Hv (P j)).2.2.2.of_dvd (dv i j ij)⟩
  intro i j ij
  exact lt_of_le_of_lt (Nat.le_of_dvd (P j).property.1 (dv i j ij)) (Hv (P j)).1

theorem family_pairs (law : IsPSet L) (hr : 0<r) (er : r%2=0)
    {f : ℕ → ℕ} (pf : ∀ i, 0<f i)
    (h : ∀ i j, i<j → pair (f i) (f j) ∈ L ∧ pair (r*f i) (r*f j) ∈ L ∧
        pair (f i) (r*f j) ∈ L ∧ pair (f j) (r*f i) ∈ L) :
    PairwiseP (Set.range f ∪ Set.range (fun i => r*f i)) L := by
  have hi (i j : ℕ) (ij : i≠j) : pair (f i) (f j) ∈ L ∧ pair (r*f i) (r*f j) ∈ L ∧
        pair (f i) (r*f j) ∈ L ∧ pair (f j) (r*f i) ∈ L := by
    rcases lt_or_gt_of_ne ij with l|l
    · exact h i j l
    obtain ⟨p,q,s,t⟩ := h j i l
    exact ⟨by rw [swap];exact p,by rw [swap];exact q,t,s⟩
  have cross (i j : ℕ) : pair (f i) (r*f j) ∈ L := by
    by_cases eq : i=j
    · subst j;exact (scaled_pair law (pf i) hr).mpr er
    exact (hi i j eq).2.2.1
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩) _ (⟨j,rfl⟩|⟨j,rfl⟩) ne
  · exact (hi i j (fun h => ne (by rw [h]))).1
  · exact cross i j
  · rw [swap];exact cross j i
  · exact (hi i j (fun h => ne (by rw [h]))).2.1

/-- Every unit class whose square is nonidentity supports an infinite
    family of blocks passing every pair test simultaneously. -/
theorem infinite_unit_class (hr : 0<r) (er : r%2=0) (ca : a.Coprime (2*r))
    (bad : ¬(a*a ≡ 1 [MOD 2*r])) :
    ∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ (∀ L : Set Pos, IsPSet L → PairwiseP S L) ∧
      {u | RatioStart S 1 r u ∧ u ≡ a [MOD 2*r]}.Infinite := by
  obtain ⟨s,t,hs,ht,es,_,C⟩ := lift_parameters hr er ca bad
  obtain ⟨e,pe,ee,ce,E⟩ := fixed_inverse hr ca hs es er
  obtain ⟨f,mono,large,cong,H⟩ := crt_chain pe (Nat.mul_pos (show 0<2*r by omega) pe)
    ce (dvd_mul_left _ _)
  have A (i : ℕ) := (cong i).of_mul_right e
  have pf (i : ℕ) : 0<f i := lt_trans pe (large i)
  refine ⟨Set.range f ∪ Set.range (fun i => r*f i),?_,?_,?_⟩
  · rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact pf i
    · exact Nat.mul_pos hr (pf i)
  · intro L law
    apply family_pairs law hr er pf
    intro i j ij
    exact cross_block law hr er ca hs ht C pe ee E (large i) (large j) (A i) (A j) (H i j ij)
  · apply (Set.infinite_range_of_injective mono.injective).mono
    rintro _ ⟨i,rfl⟩
    refine ⟨⟨(A i).gcd_eq.trans ca.gcd_eq_one,?_,?_⟩,A i⟩
    · rw [one_mul];exact Or.inl ⟨i,rfl⟩
    · rw [one_mul];exact Or.inr ⟨i,rfl⟩

/-- Exact classification for infinite pairwise-P blocks with starts coprime
    to the multiplier. The excluded even multipliers are 2, 4, 6, and 12. -/
theorem infinite_ratio_iff (law : IsPSet L) (hr : 1<r) :
    (∃ S : Set ℕ, (∀ x ∈ S, 0<x) ∧ PairwiseP S L ∧ {u | RatioStart S 1 r u}.Infinite) ↔
    r%2=0 ∧ ¬r∣12 := by
  constructor
  · rintro ⟨S,pos,P,I⟩
    obtain ⟨u,hu⟩ := I.nonempty
    change RatioStart S 1 r u at hu
    obtain ⟨_,x,y⟩ := hu
    rw [one_mul] at x y
    have p := pos u x
    have l := Nat.mul_lt_mul_of_pos_right hr p
    rw [one_mul] at l
    have er := (scaled_pair law p (by omega : 0<r)).mp (P u x (r*u) y l.ne)
    exact ⟨er,fun h => I (ratio_finite law P (by decide) (by omega) er h)⟩
  · rintro ⟨er,big⟩
    obtain ⟨a,c,h⟩ := unit_obstruction (by omega) big
    obtain ⟨S,pos,P,I⟩ := infinite_unit_class (by omega) er c h
    exact ⟨S,pos,P L law,I.mono (fun _ hx => hx.1)⟩

#print axioms infinite_unit_class
#print axioms infinite_ratio_iff
end PairWindow
