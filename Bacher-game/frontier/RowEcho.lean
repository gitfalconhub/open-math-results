import RowCauses

/-!
If the previous row caused the latest interruption at the right site,
the next block must contain a mixed entry. This excludes an odd time
because mixed entries vanish throughout the following even block.
-/
namespace BCert.Row12.Interrupt
variable {L : Set Pos} {i r n a b j : ℕ}

/-- A move of length i-1 from the shifted middle site lands at j.
    The other two E moves land at sites already excluded by E(i,j-2).
    Thus either the next block interrupts, or a mixed entry is true. -/
theorem echo (law : IsPSet L) (hi : 3 ≤ i) (hj : 2*i+2 < j)
    (left : E L i (j-2)) (prev : E L (i-1) j) :
    E L i (j+i-1) ∨ H L i (j+i-2) := by
  by_cases mix : H L i (j+i-2)
  · exact Or.inr mix
  have above : ¬E L (i-1) (j+i-1) := by
    intro e
    have u := ((stepE law (by omega : 2 ≤ i-1) (by omega : 2*(i-1)<j+i-1)).mp e).2.2.1
    rw [show j+i-1-(i-1)=j by omega] at u
    exact u prev
  have later : ¬E L i (j+i-2) := by
    intro e
    have u := ((stepE law (by omega : 2 ≤ i) (by omega : 2*i<j+i-2)).mp e).2.2.1
    rw [show j+i-2-i=j-2 by omega] at u
    exact u left
  have before : ¬E L i (j-1) := by
    intro e
    have u := ((stepE law (by omega : 2 ≤ i) (by omega : 2*i<j-1)).mp e).2.1
    rw [show j-1-1=j-2 by omega] at u
    exact u left
  left
  rw [stepE law (by omega : 2 ≤ i) (by omega : 2*i<j+i-1),
    show j+i-1-1=j+i-2 by omega,show j+i-1-i=j-1 by omega]
  exact ⟨above,later,before,mix⟩

theorem nextMix (law : IsPSet L) (hi : 3 ≤ i) (pr : 0<r)
    (x : Stamp L i r n a) (y : Stamp L i (r+1) n b)
    (up : a<b) (big : 2≤b) (diff : a%2≠b%2) (future : b<n)
    (prev : E L (i-1) (col i (r+1) b)) : H L i (col i r (b+1)) := by
  have left : E L i (col i (r+1) b-2) := by
    rw [show col i (r+1) b-2=col i r b by unfold col;omega]
    exact (x.read b (by omega) up.le y.bound).mpr (by omega)
  have hj : 2*i+2 < col i (r+1) b := by
    have := Nat.mul_le_mul_left i big
    unfold col
    omega
  have e := echo law hi hj left prev
  rw [show col i (r+1) b+i-1=col i (r+1) (b+1)-1 by unfold col;rw [Nat.mul_succ i b];omega,
    show col i (r+1) b+i-2=col i r (b+1) by unfold col;rw [Nat.mul_succ i b];omega] at e
  exact e.resolve_left (fun z => y.clear (b+1) (by omega) (by omega) future (Or.inr (Or.inl z)))

/-- A strict rise of the last interruption with different parity
    has only one possible source at each time parity. -/
theorem sharp (law : IsPSet L) (hi : 3 ≤ i) (pr : 0<r) (inside : 2*r+1 < i)
    (x : Stamp L i r n a) (y : Stamp L i (r+1) n b)
    (up : a<b) (big : 2≤b) (diff : a%2≠b%2) (even : n%2=0) :
    ¬E L i (col i (r+1) b - 1) ∧
    ((b%2=0 ∧ E L (i-1) (col i (r+1) b) ∧
        (b<n → H L i (col i r (b+1)))) ∨
     (b%2=1 ∧ ¬E L (i-1) (col i (r+1) b) ∧ H L i (col i (r+1) b-1))) := by
  obtain ⟨off,src⟩ := rightCause law (by omega) pr inside x y up big diff
  refine ⟨off,?_⟩
  by_cases parity : b%2=0
  · have prev := src.resolve_right (fun z => by have := z.1;omega)
    exact Or.inl ⟨parity,prev,fun z => nextMix law hi pr x y up big diff z prev⟩
  have no : ¬E L (i-1) (col i (r+1) b) := by
    intro prev
    have ub := y.bound
    have mix := nextMix law hi pr x y up big diff (by omega) prev
    have div : (col i r (b+1))/i=b+1 := by
      rw [show col i r (b+1)=2*r+i*(b+1) by unfold col;omega,
        Nat.add_mul_div_left _ _ (by omega : 0 < i),
        Nat.div_eq_of_lt (by omega : 2*r < i),Nat.zero_add]
    exact evenBan law (by omega : 0 < i) (show (col i r (b+1)/i)%2=0 by omega) mix
  exact Or.inr ⟨by omega,no,(src.resolve_left no).2⟩

#print axioms echo
#print axioms nextMix
#print axioms sharp
end BCert.Row12.Interrupt
