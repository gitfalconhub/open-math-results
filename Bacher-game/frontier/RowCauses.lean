import RowInterrupt

/-!
Classify a change of the final answer using the order of two
neighboring time stamps. Only the row above can cause a later
interruption on the right at even time.
-/
namespace BCert.Row12.Interrupt
open Progression
variable {L : Set Pos} {i r n a b k : ℕ}

theorem rightCause (law : IsPSet L) (hi : 2 ≤ i) (pr : 0<r)
    (inside : 2*r+1 < i)
    (x : Stamp L i r n a) (y : Stamp L i (r+1) n b)
    (up : a<b) (big : 2≤b) (diff : a%2≠b%2) :
    ¬E L i (col i (r+1) b - 1) ∧
    (E L (i-1) (col i (r+1) b) ∨
      (b%2=1 ∧ H L i (col i (r+1) b - 1))) := by
  have left := (x.read b (by omega) up.le y.bound).mpr (by omega)
  have mid : col i (r+1) b-1 = col i r b+1 := by unfold col;omega
  have out : 2*i < col i (r+1) b-1 := by
    have h : 2*i < col i r b := by
      have z := Nat.mul_le_mul_left i big
      unfold col
      omega
    omega
  have off : ¬E L i (col i (r+1) b-1) := by
    intro e
    have u := ((stepE law hi out).mp e).2.1
    rw [mid,Nat.add_sub_cancel] at u
    exact u left
  refine ⟨off,?_⟩
  rcases y.cause big with prev|near|mix
  · exact Or.inl prev
  · exact (off near).elim
  have div : (col i (r+1) b-1)/i = b := by
    rw [show col i (r+1) b-1 = 2*r+1+i*b by unfold col;omega,
      Nat.add_mul_div_left _ _ (by omega : 0 < i),Nat.div_eq_of_lt inside,Nat.zero_add]
  have odd : b%2=1 := by
    by_contra no
    exact evenBan law (by omega : 0 < i)
      (show ((col i (r+1) b-1)/i)%2=0 by omega) mix
  exact Or.inr ⟨odd,mix⟩

/-- Sufficient list of possible causes for an adjacent pair
    satisfying the two dictates of the absence of a partner. -/
def Candidate (L : Set Pos) (k r a b : ℕ) : Prop :=
  (b<a ∧ a%2≠r%2) ∨
  (a<b ∧ b%2=r%2 ∧
    (b=1 ∨ (¬E L (2*k) (col (2*k) (r+1) b-1) ∧
      (E L (2*k-1) (col (2*k) (r+1) b) ∨
      (b%2=1 ∧ H L (2*k) (col (2*k) (r+1) b-1))))))

theorem adjacent (law : IsPSet L) (pr : 0<r) (rk : r+1<k)
    (x : Stamp L (2*k) r (2*k+2) a) (y : Stamp L (2*k) (r+1) (2*k+2) b)
    (u : Probe L 1 k r ↔ r%2=0)
    (v : Probe L 1 k (r+1) ↔ (r+1)%2=0) :
    Candidate L k r a b := by
  rw [probe x] at u
  rw [probe y] at v
  by_cases gt : b<a
  · exact Or.inl ⟨gt,by omega⟩
  refine Or.inr ⟨by omega,by omega,?_⟩
  by_cases e : b=1
  · exact Or.inl e
  exact Or.inr (rightCause law (by omega) pr (by omega) x y
    (by omega) (by omega) (by omega))

/-- A certificate for a single odd index. A smaller number of
    candidate edges than adjacent marked pairs forces a partner. -/
theorem localPartner (law : IsPSet L) (odd : k%2=1) (times : ℕ → ℕ)
    (st : ∀ r, 0<r → r<k → Stamp L (2*k) r (2*k+2) (times r))
    (S C : Finset ℕ)
    (sites : ∀ r ∈ S, UnitRows.Marked L k r ∧ UnitRows.Marked L k (r+1))
    (cover : ∀ r ∈ S, Candidate L k r (times r) (times (r+1)) → r ∈ C)
    (small : C.card < S.card) : UnitRows.Partner k := by
  by_contra miss
  apply (Nat.not_le.mpr small)
  apply Finset.card_le_card
  intro r hr
  obtain ⟨m,v⟩ := sites r hr
  exact cover r hr (adjacent law m.1 v.2.1 (st r m.1 m.2.1) (st _ v.1 v.2.1)
    (UnitRows.forced law odd miss m) (UnitRows.forced law odd miss v))

#print axioms localPartner
#print axioms rightCause
#print axioms adjacent
end BCert.Row12.Interrupt
