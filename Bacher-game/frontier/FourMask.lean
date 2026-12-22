import FourTail

namespace BCert.FourTail
variable {V W : ℕ → Prop} {b r : ℕ}

/-- There are two occupied classes, five empty classes and one unrestricted class. -/
structure Mask (V : ℕ → Prop) (b r : ℕ) : Prop where
  h0 : On V r True
  h1 : On V (r+b) False
  h2 : On V (r+2*b) True
  h3 : On V (r+3*b) False
  h4 : On V (r+4*b) False
  h6 : On V (r+6*b) False
  h7 : On V (r+7*b) False

theorem step (row : Row b V W) (hb : 4<b) (odd : b%2=1) (old : Mask W (b-4) r) :
    Mask V b (r+3*b) ∨ Mask V b (r+b) := by
  have v0 := row.ban old.h0
  have v2 : On V (r+2*b) False := (row.ban old.h2).eq (by omega)
  have w3 : On W (r+3*b) False := old.h7.eq (by omega)
  have w5 : On W (r+5*b) False := old.h1.eq (by omega)
  have good : On V (r+3*b) True ∧ On V (r+3*b+4) False := by
    rcases row.stable w3 v2 (by omega) with h | ⟨nv3,v7⟩
    · exact h
    have v4 := row.fill old.h4 v0 nv3 (by omega) (by omega)
    have v5 : On V (r+5*b) False := row.block v4 (by omega)
    have v6 := row.fill old.h6 v2 v5 (by omega) (by omega)
    have nv7 : On V (r+3*b+4) False := row.block v6 (by omega)
    obtain ⟨m,h⟩ := nv7
    obtain ⟨n,g⟩ := v7
    let x := r+3*b+4+8*(m+n)
    exact ((h x (by unfold x;omega) (by unfold x;omega)).mp
      ((g x (by unfold x;omega) (by unfold x;omega)).mpr trivial)).elim
  have v3 := good.1
  have v4 : On V (r+4*b) False := row.block v3 (by omega)
  have v7 : On V (r+7*b) False := good.2.eq (by omega)
  rcases row.stable w5 v4 (by omega) with ⟨v5,v1⟩ | ⟨v5,v1⟩
  · exact .inl ⟨v3,v4.eq (by omega),v5.eq (by omega),row.block v5 (by omega),
      v7.eq (by omega),v1.eq (by omega),v2.eq (by omega)⟩
  · exact .inr ⟨v1.eq (by omega),v2.eq (by omega),v3.eq (by omega),v4.eq (by omega),
      v5.eq (by omega),v7.eq (by omega),v0.eq (by omega)⟩

end BCert.FourTail
