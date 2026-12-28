import Blocker

/-! In the even half of a quotient pair, each loss of a one on a
spacing-two grid either descends from a nearby loss two quotients ago
or has an explicit witness in the intermediate quotient. -/
namespace BCert.Row12.Travel
variable {L : Set Pos} {i j : ℕ}

/-- A change from one to zero. -/
def Fall (L : Set Pos) (i j : ℕ) : Prop :=
  E L i (j-2) ∧ ¬E L i j

def Source (L : Set Pos) (i j : ℕ) : Prop :=
  Block L i (j-i-2) ∨ Block L (i-1) (j-i+1)

theorem liftFall (law : IsPSet L) (hi : 3 ≤ i) (hj : 4*i ≤ j)
    (q : ((j-1)/i)%2=0) (h : Fall L i j) (n : ¬Source L i j) :
    Fall L i (j-2*i) ∨ Fall L i (j-2*i+2) := by
  unfold Source at n
  rw [not_or] at n
  have l := (stepE law (by omega : 2 ≤ i) (by omega : 2*i<j-2)).mp h.1
  have mid : ¬E L i (j-i-2) := by
    rw [show j-i-2=j-2-i by omega]
    exact l.2.2.1
  have a : E L i (j-2*i-2) := by
    rw [clearToggle law (by omega) (by omega) n.1,
      show j-i-2-i = j-2*i-2 by omega] at mid
    exact not_not.mp mid
  by_cases b : E L i (j-2*i)
  · refine Or.inr ⟨by simpa using b,?_⟩
    have c : ¬E L i (j-i) := by
      intro g
      have m := (stepE law (by omega : 2 ≤ i) (by omega : 2*i<j-i)).mp g
      exact m.2.2.1 (by rwa [show j-i-i=j-2*i by omega])
    have d : ¬E L i (j-1) :=
      fun g => ((stepE law (by omega : 2 ≤ i) (by omega : 2*i<j-1)).mp g).2.1 h.1
    have top : E L (i-1) j := by
      by_contra v
      exact h.2 ((stepE law (by omega) (by omega)).mpr ⟨v,d,c,evenBan law (by omega) q⟩)
    have miss : ¬E L (i-1) (j-i+1) := by
      rw [show j-i+1=j-(i-1) by omega]
      exact ((stepE law (by omega : 2 ≤ i-1) (by omega : 2*(i-1)<j)).mp top).2.2.1
    rw [clearToggle law (by omega) (by omega) n.2,
      show j-i+1-(i-1) = j-2*i+2 by omega] at miss
    intro e
    exact ((stepE law (by omega : 2 ≤ i) (by omega : 2*i<j-2*i+2)).mp e).1
      (not_not.mp miss)
  exact Or.inl ⟨a,b⟩

def Charge (L : Set Pos) (i j : ℕ) : Prop :=
  ¬OpenPair i (j-i-2) ∨ ¬OpenPair (i-1) (j-i+1) ∨
  Diamond L i (j-i-2) ∨ Diamond L (i-1) (j-i+1)

theorem fallOrCharge (law : IsPSet L) (hi : 6 ≤ i) (hj : 4*i ≤ j)
    (q : ((j-1)/i)%2=0) (h : Fall L i j) :
    Fall L i (j-2*i) ∨ Fall L i (j-2*i+2) ∨ Charge L i j := by
  by_cases src : Source L i j
  · refine Or.inr (Or.inr ?_)
    by_cases p : OpenPair i (j-i-2)
    · by_cases r : OpenPair (i-1) (j-i+1)
      · refine Or.inr (Or.inr ?_)
        exact Or.imp (locate law (by omega) (by omega) p)
          (locate law (by omega) (by omega) r) src
      exact Or.inr (Or.inl r)
    exact Or.inl p
  exact Or.imp_right Or.inl (liftFall law (by omega) (by omega) q h src)

#print axioms liftFall
#print axioms fallOrCharge
end BCert.Row12.Travel
