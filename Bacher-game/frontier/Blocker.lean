import DiagonalD

/-! Localizing a failed toggle to a short list of odd-odd outcomes.
This uses the exact game laws, before the eventual periodic regime. -/
namespace BCert.Row12.Travel
variable {L : Set Pos} {i x : ℕ}

/-- The three obstructions to toggling from the preceding quotient. -/
def Block (L : Set Pos) (i x : ℕ) : Prop :=
  E L (i-1) x ∨ E L i (x-1) ∨ H L i (x-1)

/-- Both mixed-entry tests used to exclude a blocker are enabled. -/
def OpenPair (i x : ℕ) : Prop :=
  ((x-2)/i)%2 = 1 ∧ ((x-1)/(i-1))%2 = 1

def Diamond (L : Set Pos) (i x : ℕ) : Prop :=
  D L (i-2) (x-1) ∨ D L (i-1) (x-2) ∨
  D L (i-4) (x-1) ∨ D L (i-3) (x-2) ∨
  D L (i-2) (x-3) ∨ D L (i-1) (x-4)

theorem backMixed (law : IsPSet L) (hi : 3 ≤ i) (hx : 2*i<x)
    (h : H L i x) : D L (i-2) x ∨ D L (i-1) (x-1) := by
  have no := (stepH law (by omega : 2 ≤ i) hx).mp h
  by_cases d : D L (i-2) x
  · exact Or.inl d
  refine Or.inr ?_
  by_contra h1
  exact no.2.1 ((stepD law (by omega) (by omega)).mpr ⟨d,h1,no.2.2.1⟩)

theorem locate (law : IsPSet L) (hi : 5 ≤ i) (hx : 2*i+3<x)
    (q : OpenPair i x) (h : Block L i x) : Diamond L i x := by
  by_contra miss
  unfold Diamond at miss
  simp only [not_or] at miss
  obtain ⟨a,b,c,d,e,f⟩ := miss
  have hm : ¬H L (i-2) (x-1) := fun m =>
    d ((backMixed law (by omega : 3 ≤ i-2) (by omega : 2*(i-2)<x-1) m).resolve_left c)
  have hn : ¬H L (i-1) (x-2) := fun m =>
    e ((backMixed law (by omega : 3 ≤ i-1) (by omega : 2*(i-1)<x-2) m).resolve_left d)
  have hp : ¬H L i (x-3) := fun m =>
    f ((backMixed law (by omega : 3 ≤ i) (by omega : 2*i<x-3) m).resolve_left e)
  rcases h with up|left|mixed
  · have no := (stepE law (by omega : 2 ≤ i-1) (by omega : 2*(i-1)<x)).mp up
    exact no.2.2.2 ((stepH law (by omega) (by omega)).mpr ⟨q.2,a,hm,hn,no.2.1⟩)
  · have no := (stepE law (by omega : 2 ≤ i) (by omega : 2*i<x-1)).mp left
    exact no.2.2.2 ((stepH law (by omega) (by omega)).mpr ⟨q.1,b,hn,hp,no.2.1⟩)
  · have no := (stepH law (by omega : 2 ≤ i) (by omega : 2*i<x-1)).mp mixed
    exact no.2.1 ((stepD law (by omega) (by omega)).mpr ⟨a,b,no.2.2.1⟩)

theorem clearToggle (law : IsPSet L) (hi : 2 ≤ i) (hx : 2*i<x)
    (clear : ¬Block L i x) : E L i x ↔ ¬E L i (x-i) := by
  unfold Block at clear
  simp only [not_or] at clear
  rw [stepE law hi hx]
  exact ⟨fun h => h.2.2.1,fun n => ⟨clear.1,clear.2.1,n,clear.2.2⟩⟩

#print axioms backMixed
#print axioms locate
#print axioms clearToggle
end BCert.Row12.Travel
