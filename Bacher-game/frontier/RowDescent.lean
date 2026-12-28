import RowEcho

/-!
When the left time is later, all interruptions at the right site
have already ceased. The previous time step matters when the
two stamps are exactly one apart. No assumption about the parity
of the stamp difference is needed.
-/
namespace BCert.Row12.Interrupt
variable {L : Set Pos} {i r n a b : ℕ}

/-- A strict descent either has support one step earlier on the right
    at the exact time of its stamp, or is supported by the preceding
    row, or by the mixed entry in an odd block. -/
theorem descent (law : IsPSet L) (hi : 3 ≤ i) (pr : 0<r) (inside : 2*r+1 < i)
    (x : Stamp L i r n a) (y : Stamp L i (r+1) n b)
    (down : b<a) (big : 2≤a) :
    (a=b+1 ∧ E L i (col i (r+1) b-1)) ∨
    (E L (i-1) (col i r a+1) ∧ ¬E L (i-1) (col i r a)) ∨
    (a%2=1 ∧ H L i (col i r a) ∧ ¬H L i (col i r a-1)) := by
  let j := col i r a
  have high : 2*i < j := by
    have := Nat.mul_le_mul_left i big
    unfold j col
    omega
  have right : ¬E L i (j+1) := by
    intro e
    have z := y.clear a big down x.bound
    rw [show j+1=col i (r+1) a-1 by unfold j col;omega] at e
    exact z (Or.inr (Or.inl e))
  have left : ¬E L i j := by
    rw [show j=col i r a from rfl,x.read a (by omega) le_rfl x.bound]
    omega
  rw [stepE law (by omega : 2 ≤ i) (by omega : 2*i<j+1),Nat.add_sub_cancel] at right
  by_cases e : E L (i-1) (j+1)
  · right
    left
    have q := ((stepE law (by omega : 2 ≤ i-1) (by omega : 2*(i-1)<j+1)).mp e).2.1
    rw [Nat.add_sub_cancel] at q
    exact ⟨e,q⟩
  by_cases h : H L i j
  · right
    right
    have div : j/i=a := by
      rw [show j=2*r+i*a by unfold j col;omega,Nat.add_mul_div_left _ _ (by omega : 0 < i),
        Nat.div_eq_of_lt (by omega : 2*r < i),Nat.zero_add]
    have odd : a%2=1 := by
      by_contra bad
      exact evenBan law (by omega : 0 < i) (show (j/i)%2=0 by omega) h
    exact ⟨odd,h,((stepH law (by omega : 2 ≤ i) high).mp h).2.2.2.1⟩
  have z : E L i (j+1-i) := by
    by_contra no
    exact right ⟨e,left,no,h⟩
  have eq : j+1-i=col i (r+1) (a-1)-1 := by
    have q : i*(a-1)+i=i*a := by
      rw [← Nat.mul_succ i (a-1),show (a-1).succ=a by omega]
    unfold j col
    omega
  rw [eq] at z
  have equal : a-1=b := by
    by_contra ne
    by_cases gt : 2≤a-1
    · exact y.clear (a-1) gt (by omega) (by have := x.bound;omega) (Or.inr (Or.inl z))
    have l := x.bound
    have base := (y.read 1 le_rfl (by omega) (by omega)).mpr (by omega)
    have wide : i < col i (r+1) 1 := by unfold col;rw [Nat.mul_one];omega
    have q := ((fullRule law (by omega : 2<2*i)
      (by omega : 2*i<2*col i (r+1) 1)).mp base).2.2.2.2.1
    rw [show 2*col i (r+1) 1-2=2*(col i (r+1) 1-1) by omega] at q
    rw [show a-1=1 by omega] at z
    exact q z
  rw [equal] at z
  exact Or.inl ⟨by omega,z⟩

/-- At even time, a drop of at least two has precisely mask 2.
    A previous-row interruption here can only accompany a drop of one. -/
theorem evenDrop (law : IsPSet L) (hi : 3 ≤ i) (pr : 0<r) (inside : 2*r+1 < i)
    (x : Stamp L i r n a) (y : Stamp L i (r+1) n b)
    (far : b+2≤a) (even : a%2=0) :
    ¬E L (i-1) (col i r a) ∧ E L i (col i r a-1) ∧ ¬H L i (col i r a-1) := by
  have h := descent law hi pr inside x y (by omega) (by omega)
  have no : ¬E L (i-1) (col i r a) := by
    rcases h with q|q|q
    · have := q.1
      omega
    · exact q.2
    have := q.1
    omega
  have div : (col i r a-1)/i=a := by
    rw [show col i r a-1=(2*r-1)+i*a by unfold col;omega,
      Nat.add_mul_div_left _ _ (by omega : 0 < i),
      Nat.div_eq_of_lt (by omega : 2*r-1 < i),Nat.zero_add]
  have mix := evenBan law (by omega : 0 < i) (show ((col i r a-1)/i)%2=0 by omega)
  exact ⟨no,((x.cause (by omega)).resolve_left no).resolve_right mix,mix⟩

#print axioms descent
#print axioms evenDrop
end BCert.Row12.Interrupt
