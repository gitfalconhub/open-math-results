import SlabBase
import AdvanceBound

/-! Compose the earlier-block argument with the original multiset game.
    The period is unchanged. The sufficient onset now has leading
    coefficient one third in the paired-row coordinates. -/
namespace BCert.Row12.Early
open Sync (row8 row6 row4 phase5EH enabled evenQuotient start7 slab)
open BCert.Advance (count)
variable {L : Set Pos} {m i j b : ℕ}

def board (L : Set Pos) : Advance.Field := ⟨E L,H L,D L⟩

theorem laws (law : IsPSet L) : Advance.Laws (board L) := by
  have r := rules law
  exact ⟨r.left,r.right,r.middle⟩

theorem prior (law : IsPSet L) : Advance.Prior (board L) := by
  refine ⟨row8 law,?_,?_⟩
  · intro i n hi ev big prev t ht
    exact even_step (rules law) hi ev big prev ht
  intro i a hi om hb eb sm pf t ht
  exact enabled (rules law) (by omega) om hb eb
    (evenQuotient (by omega) eb sm) pf _ ht

theorem odd (law : IsPSet L) (hm : 9 ≤ m) (om : m%2=1)
    (hj : m*count m ≤ j) : Phase L m j :=
  Advance.fullOdd (laws law) (prior law) hm om hj

theorem even (law : IsPSet L) (hi : 10 ≤ i) (ev : i%2=0)
    (hj : (i-1)*count (i-1)+1 ≤ j) : Phase L i j := by
  have h := Advance.fullEven (laws law) (prior law) (by omega : 9 ≤ i-1) (by omega) hj
  rw [show i-1+1=i by omega] at h
  exact h

/-- Sufficient column. The four small odd/even pairs are separated
    from the uniform formula, so it applies to every positive row. -/
def onset (i : ℕ) : ℕ :=
  if i ≤ 2 then T i else
  if i ≤ 4 then i+9 else
  if i ≤ 6 then i+19 else
  if i ≤ 8 then i+35 else
  if i%2=1 then i*count i else (i-1)*count (i-1)+1

theorem settled (law : IsPSet L) (hi : 0 < i) (hj : onset i ≤ j) : Phase L i j := by
  unfold onset at hj
  split at hj
  · exact tail law hi hj
  split at hj
  · by_cases e : i=3
    · subst i
      exact enabled (m:=3) (b:=4) (rules law) (by decide) (by decide) (by decide)
        (by decide) (by decide) (fun _ hr => tail law (by decide : 0 < 2) (le_trans (by decide : T (3-1) ≤ 3*(4-1)) hr)) _ hj
    have eq : i=4 := by omega
    subst i
    exact row4 law _ hj
  split at hj
  · by_cases e : i=5
    · subst i
      have p := phase5EH law (t:=j) (by omega)
      rw [Phase,if_pos (by decide)]
      exact ⟨p.1,p.2.1 hj,p.2.2⟩
    have eq : i=6 := by omega
    subst i
    exact row6 law _ hj
  split at hj
  · by_cases e : i=7
    · subst i
      exact slab (m:=7) (b:=6) (rules law) (by decide) (by decide) (by decide)
        (by decide) (fun _ h => row6 law _ (by omega)) (start7 law) hj
    have eq : i=8 := by omega
    subst i
    exact row8 law _ hj
  split at hj
  · exact odd law (by omega) (by omega) hj
  exact even law (by omega) (by omega) hj


theorem size (hi : 9 ≤ i) : 3*onset i ≤ i^2+11*i := by
  unfold onset
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  by_cases om : i%2=1
  · rw [if_pos om]
    have q := Nat.mul_le_mul_left i (Advance.round hi om).2.2.2.1
    rw [← Nat.mul_assoc,Nat.mul_comm i 3,Nat.mul_assoc,Nat.mul_add,Nat.mul_comm i 11] at q
    simpa [sq] using q
  rw [if_neg om]
  have q := Nat.mul_le_mul_left (i-1)
    (Advance.round (by omega : 9 ≤ i-1) (by omega)).2.2.2.1
  have p : i-1+11=i+10 := by omega
  rw [p,← Nat.mul_assoc,Nat.mul_comm (i-1) 3,Nat.mul_assoc,Nat.mul_add,Nat.sub_mul i 1 i,
      Nat.one_mul,Nat.mul_comm (i-1) 10] at q
  rw [sq]
  omega

theorem ltOnset (hi : 0 < i) (hj : onset i ≤ j) : i < j := by
  unfold onset at hj
  split at hj
  · have := large hi hj
    omega
  split at hj
  · omega
  split at hj
  · omega
  split at hj
  · omega
  split at hj
  · have := Advance.enough (by omega : 9 ≤ i)
    omega
  have := Advance.enough (by omega : 9 ≤ i-1)
  omega

/- The two period deductions adapt the existing Row12Period proof.
   Only the onset and its justification have changed. -/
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



/-- Rows with third heap 72 or 73. -/
theorem at72 (law : IsPSet L) (hb : 982 ≤ b) :
    (P L 72 (b+144) ↔ P L 72 b) ∧ (P L 73 (b+144) ↔ P L 73 b) :=
  period law (by decide : 0 < 36) hb

#print axioms settled
#print axioms size
#print axioms period
#print axioms at72
end BCert.Row12.Early
