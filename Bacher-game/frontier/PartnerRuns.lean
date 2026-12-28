import Partners

/-!
One does not need a partner at every large index. Arbitrarily long
success intervals suffice, even if there are gaps between them.
-/
namespace BCert.Row12.UnitRows
open Progression
variable {L : Set Pos}

/-- Every sufficiently long interval contains a member of this course.
    The length is allowed to depend on the course. -/
theorem Course.meet (s : Course) :
    ∃ n : ℕ, 0<n ∧ ∀ b : ℕ, ∃ k, b<k ∧ k≤b+n ∧ s.has k := by
  obtain ⟨z,pz,hz⟩ := s.above 0
  refine ⟨z+2*s.m,by omega,?_⟩
  intro b
  let j:=b/(2*s.m)+1
  let k:=z+2*s.m*j
  have pos : 0<2*s.m := by have := s.positive;omega
  have lo := Nat.mod_lt b pos
  have eq := Nat.mod_add_div b (2*s.m)
  have span : b<k ∧ k≤b+(z+2*s.m) ∧ z≤k := by
    unfold k j
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have back : k ≡ z [MOD 2*s.m] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  refine ⟨k,span.1,span.2.1,hz.1.trans_le span.2.2,?_,(back.of_mul_left 2).trans hz.2.2⟩
  exact (back.of_mul_right _).trans (show z ≡ 1 [MOD 2] from hz.2.1)

/-- An interval of length n tests only its odd indices. -/
def LongRuns (P : ℕ → Prop) : Prop :=
  ∀ n : ℕ, 0<n → ∃ b : ℕ, ∀ k, b<k → k≤b+n → k%2=1 → P k

theorem runsMeet {P : ℕ → Prop} (h : LongRuns P) (s : Course) :
    ∃ k, s.has k ∧ P k := by
  obtain ⟨n,pn,every⟩ := s.meet
  obtain ⟨b,yes⟩ := h n pn
  obtain ⟨k,lo,hi,hk⟩ := every b
  exact ⟨k,hk,yes k lo hi hk.2.1⟩

/-- A direct reduction with no reference to a fixed game kernel.
    Each index in each run may have a different witness. -/
theorem fromRuns (h : LongRuns Partner) (b : ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, b < f i ∧ f i%2=1) ∧
      ∀ i j, i<j → (f j).Coprime (f i) ∧
        Good (members [4*f j,4*f i,2,1]) := by
  obtain ⟨L,law⟩ := exists_game
  let s : Course := ⟨1,1,b,by decide,by decide,by decide⟩
  have ladder : Ladder (fun _ => True) s 1 := by
    apply build law (by decide)
    intro t _
    obtain ⟨k,hk,hit⟩ := runsMeet h t
    exact ⟨k,hk,trivial,hit_of_partner law (by have := hk.1;omega) hit⟩
  obtain ⟨f,inc,all,good⟩ := ladder
  refine ⟨f,inc,fun i => ⟨(all i).1.1,(all i).1.2.1⟩,?_⟩
  intro i j hij
  simpa only [Nat.one_mul] using good i j hij

/-- One pair of reflected four-pile losses per odd index is enough.
    The scale may vary in the tests but is fixed in the conclusion. -/
theorem reflectedRuns (law : IsPSet L) (D : Finset ℕ) (pos : ∀ d∈D, 0<d)
    (h : LongRuns (fun k => ∃ d∈D, Mirror L d k)) (b : ℕ) :
    ∃ d∈D, ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, b < f i ∧ f i%2=1) ∧
      ∀ i j, i<j → (f j).Coprime (f i) ∧
        Good (members [4*(d*f j),4*(d*f i),2,1]) := by
  let s : Course := ⟨1,1,b,by decide,by decide,by decide⟩
  have supply : ∀ t : Course, t.finer s →
      ∃ d∈D, ∃ k, t.has k ∧ True ∧ Mirror L d k := by
    intro t _
    obtain ⟨k,hk,d,hd,hit⟩ := runsMeet h t
    exact ⟨d,hd,k,hk,trivial,hit⟩
  obtain ⟨d,hd,f,inc,all,good⟩ := pickScale law s (fun _ => True) D pos supply
  exact ⟨d,hd,f,inc,fun i => ⟨(all i).1.1,(all i).1.2.1⟩,good⟩

/-- Negation forces failures with bounded gaps at one fixed scale. -/
theorem boundedGaps (none : ¬Family) :
    ∃ n : ℕ, 0<n ∧ ∀ b : ℕ, ∃ k, b<k ∧ k≤b+n ∧ k%2=1 ∧ ¬Partner k := by
  obtain ⟨t,_,miss⟩ := emptyCourse none ⟨1,1,0,by decide,by decide,by decide⟩
  obtain ⟨n,pn,every⟩ := t.meet
  refine ⟨n,pn,?_⟩
  intro b
  obtain ⟨k,lo,hi,hk⟩ := every b
  exact ⟨k,lo,hi,hk.2.1,miss k hk⟩

#print axioms Course.meet
#print axioms fromRuns
#print axioms reflectedRuns
#print axioms boundedGaps
end BCert.Row12.UnitRows
