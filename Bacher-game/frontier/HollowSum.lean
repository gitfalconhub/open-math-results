import LastHollow

/-! The seven possible odd-odd witnesses have just two different
coordinate sums. This prevents sharing across distant centers. -/
namespace BCert.Row12.LeftCertificate
open Travel BCert.Row12.Warm Early Progression Ends
variable {L : Set Pos} {k n r c : ℕ}

variable {u s : ℕ}

/-- A coordinate sum of a real odd-odd losing entry just above row 2k. -/
def OnLine (L : Set Pos) (k s : ℕ) : Prop :=
  ∃ b j, 2*k-4 ≤ b ∧ b < 2*k ∧ D L b j ∧ b+j=s

theorem compact_mark (h : Mark L k n r) (hk : 5 ≤ k) :
    ∃ u s, r ≤ u ∧ u ≤ r+1 ∧ s+5=slot k (n+1) u ∧ OnLine L k s := by
  have bound : 4 ≤ mid k n r := by
    have p := Nat.mul_le_mul_left (2*k) (show 1 ≤ 2*n+1 by omega)
    unfold mid
    omega
  have one := slot_mid k n r
  have two : slot k (n+1) (r+1) = slot k (n+1) r + 2 := by unfold slot;omega
  have point {b j : ℕ} (g : D L b j) (lo : 2*k-4 ≤ b) (hi : b < 2*k)
      (w : b+j+5=slot k (n+1) r ∨ b+j+5=slot k (n+1) (r+1)) :
      ∃ u s, r ≤ u ∧ u ≤ r+1 ∧ s+5=slot k (n+1) u ∧ OnLine L k s := by
    rcases w with w|w
    · exact ⟨r,b+j,le_rfl,by omega,w,b,j,lo,hi,g,rfl⟩
    exact ⟨r+1,b+j,by omega,le_rfl,w,b,j,lo,hi,g,rfl⟩
  unfold Mark Diamond at h
  rcases h with (h|h|h|h|h|h)|h <;> exact point h (by omega) (by omega) (by omega)

/-- The slot index u is confined to four consecutive positions. -/
structure ChangeWitness (L : Set Pos) (k c n r u s : ℕ) : Prop where
  turn : Turning L k c n r
  lower : r ≤ u
  upper : u ≤ r+1
  number : s+5=slot k (n+1) u
  real : OnLine L k s

theorem Turning.witness (h : Turning L k c n r) (hk : 5 ≤ k) :
    ∃ u s, ChangeWitness L k c n r u s := by
  obtain ⟨u,s,a,b,g,p⟩ := compact_mark h.paid hk
  exact ⟨u,s,h,a,b,g,p⟩

theorem ChangeWitness.location (h : ChangeWitness L k c n r u s) : c ≤ u+1 ∧ u ≤ c+2 := by
  have := h.turn.lo
  have := h.turn.hi
  have := h.lower
  have := h.upper
  omega

theorem ChangeWitness.separate {d m t v y : ℕ} (a : ChangeWitness L k c n r u s)
    (b : ChangeWitness L k d m t v y) (gap : c+4 ≤ d) (fit : d+2 ≤ k) :
    r < t ∧ u < v ∧ s ≠ y := by
  have l := a.turn.hi
  have h := b.turn.lo
  have p := a.location
  have q := b.location
  refine ⟨by omega,by omega,?_⟩
  have e := a.number
  have f := b.number
  unfold slot at e f
  rcases le_or_gt n m with le|gt
  · have := Nat.mul_le_mul_left (2*k) (by omega : 2*(n+1) ≤ 2*(m+1))
    omega
  have g := Nat.mul_le_mul_left (2*k) (by omega : 2*(m+1)+2 ≤ 2*(n+1))
  rw [Nat.mul_add] at g
  omega

#print axioms compact_mark
#print axioms Turning.witness
#print axioms ChangeWitness.location
#print axioms ChangeWitness.separate

end BCert.Row12.LeftCertificate
