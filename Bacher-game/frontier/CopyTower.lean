import CopyFactors

/- If A blocks infinitely many copies in any good superset, both of the easier
   alternatives in the subsequence theorem are impossible for the scales
   in a hypothetical infinite family of copies containing a small ratio. -/
namespace BCert.Copies
open Residues
variable {S A : Set ℕ} {x g h : ℕ → ℕ} {k r : ℕ}

private theorem no_chain (trapped : Stops A) (good : Good S)
    (F : Frame (Occurs A S) x g h) (chain : ∀ i j, i < j → 2*x i ∣ x j) :
    False := by
  have pos := F.pos 0
  have fin : (Occurs A {y | x 0*y ∈ S}).Finite :=
    trapped _ (pull good pos) (fun t ht => (F.inside 0).2 t ht)
  obtain ⟨B,upper⟩ := fin.bddAbove
  let j := x 0 * B + 1
  have dv : x 0 ∣ x j := dvd_trans (dvd_mul_left _ 2) (chain 0 j (by unfold j;omega))
  obtain ⟨u,eq⟩ := dv
  have lo : j ≤ x j := F.grows.id_le j
  have hit : u ∈ Occurs A {y | x 0*y ∈ S} := by
    refine ⟨Nat.pos_of_ne_zero (fun e => ?_),?_⟩
    · have p := F.pos j
      rw [eq,e,mul_zero] at p
      omega
    intro a ha
    change x 0 * (u*a) ∈ S
    rw [←Nat.mul_assoc,←eq]
    exact (F.inside j).2 a ha
  have le : u ≤ B := upper hit
  have lt := Nat.mul_le_mul_left (x 0) le
  rw [eq] at lo
  unfold j at lo
  omega

/-- At each earlier index i the set obtained by dividing the multiples
    of g i by g i contains h i times A, plus arbitrarily large copies
    on scales coprime to h i. -/
theorem escape (good : Good S) (F : Frame (Occurs A S) x g h) (i : ℕ) :
    ∃ T : Set ℕ, Good T ∧ h i ∈ Occurs A T ∧
      ∀ B : ℕ, ∃ u ∈ Occurs A T, B < u ∧ (h i).Coprime u := by
  let T := {v | g i * v ∈ S}
  refine ⟨T,pull good (F.gp i),⟨F.hp i,?_⟩,?_⟩
  · intro a ha
    change g i*(h i*a) ∈ S
    rw [←Nat.mul_assoc,F.split]
    exact (F.inside i).2 a ha
  intro B
  let j := g i*B+i+1
  have lt : i < j := by unfold j;omega
  let u := g j/g i * h j
  have eq : g i*u=x j := by
    unfold u
    rw [←Nat.mul_assoc,Nat.mul_div_cancel' (F.tower lt),F.split]
  have big : B < u := by
    have le : j ≤ x j := F.grows.id_le j
    suffices g i*B < g i*u from Nat.lt_of_mul_lt_mul_left this
    rw [eq]
    exact lt_of_lt_of_le (by unfold j;omega) le
  refine ⟨u,⟨by omega,?_⟩,big,F.quot lt⟩
  intro a ha
  change g i*(u*a) ∈ S
  rw [←Nat.mul_assoc,eq]
  exact (F.inside j).2 a ha

theorem tower (trapped : Stops A) (good : Good S) (inf : (Occurs A S).Infinite)
    (pk : 0 < k) (pr : 0 < r) (even : r%2=0) (small : r ∣ 12)
    (a : k ∈ A) (b : k*r ∈ A) (B : ℕ → ℕ) :
    ∃ x g h, Frame (Occurs A S) x g h ∧ Separated B x h ∧
      (∀ i j, i < j → (B (x i)+1)*g i < g j) ∧
      (∀ i, ∃ N, ∀ j ≥ N, i < j ∧ ¬(g j/g i).Coprime (2*r)) ∧
      ∀ i, ∃ T : Set ℕ, Good T ∧ h i ∈ Occurs A T ∧
        ∀ b : ℕ, ∃ u ∈ Occurs A T, b < u ∧ (h i).Coprime u := by
  obtain ⟨x,g,h,F,P⟩ := patterns B inf (scales_good good pk a)
  have grow := factor good pk pr even small a b F
  rcases P with chain|⟨sep,fix|dynamic⟩
  · exact (no_chain trapped good F chain).elim
  · obtain ⟨d,pd,e,_⟩ := fix
    obtain ⟨N,big⟩ := grow 0
    have h := (big N le_rfl).2
    rw [e,e,Nat.div_self pd] at h
    exact (h (Nat.coprime_one_left _)).elim
  exact ⟨x,g,h,F,sep,dynamic,grow,escape good F⟩

#print axioms escape
#print axioms tower
end BCert.Copies
