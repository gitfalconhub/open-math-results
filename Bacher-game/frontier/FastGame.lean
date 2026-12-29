import FastSeed
import FastBound

/-!
Translate the new margin-three estimate to the original game.
The period deduction is the same as in RowEarlier.lean.
-/
namespace BCert.Row12.Faster
open BCert.Advance.Fast (count)
variable {L : Set Pos} {i m j b : ℕ}

theorem seed (law : IsPSet L) : Advance.Fast.Seed (Early.board L) := by
  intro x lo hi odd
  rcases (show x=7 ∨ x=9 ∨ x=11 ∨ x=13 ∨ x=15 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · exact Early.seed7 law
  · exact Early.seed9 law
  · exact Early.seed11 law
  · exact Early.seed13 law
  · exact Early.seed15 law

theorem odd (law : IsPSet L) (hm : 7 ≤ m) (om : m%2=1)
    (hj : m*count m ≤ j) : Phase L m j :=
  (Advance.Fast.ready (Early.laws law) (Early.prior law) (seed law) hm om).1 j hj

theorem clear (law : IsPSet L) (hm : 17 ≤ m) (om : m%2=1)
    (hj : m*(count m-1) < j) (ev : j%2=0) : ¬E L m j :=
  (Advance.Fast.ready (Early.laws law) (Early.prior law) (seed law)
    (by omega) om).2 hm j hj ev

theorem even (law : IsPSet L) (hi : 8 ≤ i) (ev : i%2=0)
    (hj : (i-1)*count (i-1)+1 ≤ j) : Phase L i j := by
  have p := Advance.Fast.fullEven (Early.laws law) (Early.prior law) (seed law)
    (by omega : 7 ≤ i-1) (by omega) hj
  rw [show i-1+1=i by omega] at p
  exact p

def onset (i : ℕ) :=
  if i<7 then Early.onset i else
    if i%2=1 then i*count i else (i-1)*count (i-1)+1

theorem settled (law : IsPSet L) (hi : 0 < i) (hj : onset i ≤ j) : Phase L i j := by
  unfold onset at hj
  split at hj
  · exact Early.settled law hi hj
  split at hj
  · exact odd law (by omega) (by omega) hj
  exact even law (by omega) (by omega) hj

theorem size (hi : 7 ≤ i) : 3*onset i ≤ i^2+7*i := by
  unfold onset
  rw [if_neg (by omega)]
  by_cases om : i%2=1
  · rw [if_pos om]
    have q := Nat.mul_le_mul_left i (show 3*count i ≤ i+7 by unfold count;omega)
    rw [← Nat.mul_assoc,Nat.mul_comm i 3,Nat.mul_assoc,Nat.mul_add,Nat.mul_comm i 7] at q
    simpa [sq] using q
  rw [if_neg om]
  have q := Nat.mul_le_mul_left (i-1)
    (show 3*count (i-1) ≤ i+6 by unfold count;omega)
  rw [← Nat.mul_assoc,Nat.mul_comm (i-1) 3,Nat.mul_assoc,Nat.mul_add,Nat.sub_mul i 1 i,
      Nat.one_mul,Nat.mul_comm (i-1) 6] at q
  rw [sq]
  omega

theorem ltOnset (hi : 0 < i) (hj : onset i ≤ j) : i < j := by
  unfold onset at hj
  split at hj
  · exact Early.ltOnset hi hj
  split at hj
  · have := Advance.Fast.enough (by omega : 7 ≤ i)
    omega
  have := Advance.Fast.enough (by omega : 7 ≤ i-1)
  omega

theorem shifts (law : IsPSet L) (hi : 0 < i) (hj : onset i≤j) :
    (E L i (j+2*i) ↔ E L i j) ∧ (H L i (j+2*i) ↔ H L i j) ∧
    (D L i (j+2*i) ↔ D L i j) := by
  classical
  have first := settled law hi hj
  have last := settled law hi (by omega : onset i≤j+2*i)
  by_cases oi : i%2=1
  · rw [Phase,if_pos oi] at first last
    rw [first.1,last.1,first.2.1,last.2.1]
    exact ⟨by omega,iff_of_false last.2.2 first.2.2,by omega⟩
  rw [Phase,if_neg oi] at first last
  by_cases oj : j%2=1
  · rw [if_pos oj] at first
    rw [if_pos (by omega)] at last
    exact ⟨iff_of_false last.1 first.1,iff_of_false last.2.2 first.2.2,
      iff_of_false last.2.1 first.2.1⟩
  have mid := settled law hi (by omega : onset i≤j+i)
  rw [Phase,if_neg oi,if_neg (by omega)] at mid
  rw [if_neg oj] at first
  rw [if_neg (by omega)] at last
  have e : E L i (j+2*i) ↔ E L i j := by
    rw [last.1,show j+2*i-i=j+i by omega,mid.1,show j+i-i=j by omega,not_not]
  have div : (j+2*i)/i=j/i+2 := by
    rw [Nat.div_eq_sub_div hi (by omega : i≤j+2*i),show j+2*i-i=j+i by omega,
      Nat.div_eq_sub_div hi (by omega : i≤j+i),show j+i-i=j by omega]
  have h : H L i (j+2*i) ↔ H L i j := by
    rw [last.2.1,first.2.1,e,div,show (j/i+2)%2=(j/i)%2 by omega]
  exact ⟨e,h,by rw [last.2.2,first.2.2,h]⟩

/-- The four-pile positions with first entries 1 and 2 and any third
    entry at least 2 repeat after 4i once the last entry reaches 2onset(i).
    The two rows 2i and 2i+1 share a period and a sufficient threshold. -/
theorem period (law : IsPSet L) (hi : 0 < i) (hb : 2*onset i≤b) :
    (P L (2*i) (b+4*i) ↔ P L (2*i) b) ∧
    (P L (2*i+1) (b+4*i) ↔ P L (2*i+1) b) := by
  let j := b/2
  have hj : onset i≤j := by dsimp [j];omega
  have hj' := ltOnset hi hj
  obtain ⟨e,h,d⟩ := shifts law hi hj
  rcases (show b=2*j ∨ b=2*j+1 by dsimp [j];omega) with be|bo
  · rw [be,show 2*j+4*i=2*(j+2*i) by omega]
    exact ⟨e,iff_of_false (mixedBan law hi (by omega : i < j+2*i))
      (mixedBan law hi (by omega : i < j))⟩
  rw [bo,show 2*j+1+4*i=2*(j+2*i)+1 by omega]
  exact ⟨h,d⟩

theorem at76 (law : IsPSet L) (hb : 1038 ≤ b) :
    (P L 76 (b+152) ↔ P L 76 b) ∧ (P L 77 (b+152) ↔ P L 77 b) :=
  period law (by decide : 0 < 38) hb

#print axioms seed
#print axioms odd
#print axioms clear
#print axioms even
#print axioms settled
#print axioms size
#print axioms period
#print axioms at76
end BCert.Row12.Faster
