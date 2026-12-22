import Row12Odd
import Row12Base

namespace BCert.Row12
variable {L : Set Pos} {i j b : ℕ}

theorem rules (law : IsPSet L) : Rules L where
  left := stepE law
  right := stepD law
  middle := stepH law

theorem tail (law : IsPSet L) (hi : 0 < i) (hj : T i≤j) : Phase L i j :=
  phases (rules law) (fun _ h => base12 law h) hi hj

theorem large (hi : 0 < i) (hj : T i≤j) : 2*i < j := by
  by_cases h : i=1
  · subst i; have : T 1=6 := by decide
    omega
  have g : 2 ≤ i := by omega
  have p := high g
  rw [spacing g] at hj
  omega

theorem shifts (law : IsPSet L) (hi : 0 < i) (hj : T i≤j) :
    (E L i (j+2*i) ↔ E L i j) ∧ (H L i (j+2*i) ↔ H L i j) ∧
    (D L i (j+2*i) ↔ D L i j) := by
  classical
  have first := tail law hi hj
  have last := tail law hi (by omega : T i≤j+2*i)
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
  have mid := tail law hi (by omega : T i≤j+i)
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
    entry at least 2 repeat after 4i once the last entry reaches 2T(i).
    The two rows 2i and 2i+1 share a period and a sufficient threshold. -/
theorem period (law : IsPSet L) (hi : 0 < i) (hb : 2*T i≤b) :
    (P L (2*i) (b+4*i) ↔ P L (2*i) b) ∧
    (P L (2*i+1) (b+4*i) ↔ P L (2*i+1) b) := by
  let j := b/2
  have hj : T i≤j := by dsimp [j];omega
  have hj' := large hi hj
  obtain ⟨e,h,d⟩ := shifts law hi hj
  rcases (show b=2*j ∨ b=2*j+1 by dsimp [j];omega) with be|bo
  · rw [be,show 2*j+4*i=2*(j+2*i) by omega]
    exact ⟨e,iff_of_false (mixedBan law hi (by omega : i < j+2*i))
      (mixedBan law hi (by omega : i < j))⟩
  rw [bo,show 2*j+1+4*i=2*(j+2*i)+1 by omega]
  exact ⟨h,d⟩

#print axioms tail
#print axioms period

end BCert.Row12
