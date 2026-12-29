import BitScanGame
namespace BCert.BitScan
open Second Window Row12 Row12.Warm Row12.Neighbors Row12.Neighbors.Six.Extra Row12.Progression
open Classical
noncomputable section
variable {L : Set Pos} {p : Field} {k N a T b : ℕ}

/-- Every indicated sample must agree with the even/odd phase. -/
def marked (k N T a : ℕ) :=
  2≤a ∧ a≤N ∧ (k/3+1≤T ∨
    (T=k/3 ∧ (a%2=1 ∨ (6≤a ∧ a%4=0))) ∨
    (k/3-1≤T ∧ 19≤a ∧ a%4=3))

theorem phaseAt (law : IsPSet L) (tr : Tracks L k N) (m : marked k N T a) :
    phase (Travel.sample L k T) a := by
  obtain ⟨lo,hi,h⟩ := m
  have big := tr.high
  have w : Travel.sample L k T a ↔ a%2=0 := by
    rcases h with late|⟨atQ,odd|⟨low,md⟩⟩|⟨late,low,md⟩
    · rw [future law (by omega) late]
      exact tr.below _ lo hi
    · subst T
      exact iff_of_false (tr.low law lo hi odd) (by omega)
    · subst T
      exact iff_of_true (tr.highBit law low hi md) (by omega)
    exact iff_of_false (tr.stableOdd law low hi md late) (by omega)
  unfold phase
  split <;> tauto

def required (p : Field) (k N : ℕ) (x : Tag) :=
  x=opp zero ∨ ∃ T a b, marked k N T a ∧ x = signed (site p k T b a) a

def conflict (p : Field) (k N : ℕ) :=
  ∃ x, required p k N x ∧ required p k N (opp x)

theorem requiredOn (law : IsPSet L) (tr : Tracks L k N) {x : Tag}
    (m : required (field L) k N x) : read (E L (2*k)) x := by
  rcases m with e|⟨t,a,b,h,e⟩
  · rw [e,oppEq]
    exact zeroOff _
  rw [e]
  have z := phaseAt law tr h
  unfold signed
  unfold phase at z
  split
  · rw [reads law];split at z <;> tauto
  rw [oppEq,reads law];split at z <;> tauto

theorem compatible (law : IsPSet L) (tr : Tracks L k N) :
    ¬conflict (field L) k N := by
  rintro ⟨x,h,g⟩
  exact (oppEq _ x).mp (requiredOn law tr g) (requiredOn law tr h)

/-- One incompatible pair of required labels would already suffice.
    The two cutoff columns and the readings may differ. -/
theorem collisionTest (law : IsPSet L) (N u : ℕ)
    (find : ∀ p : ℕ, u<p → p.Prime → p%360=359 → N<p → conflict (field L) p N) :
    Family := by
  by_contra none
  obtain ⟨_,_,ps⟩ := alignedPrimes law none N
  obtain ⟨p,gt,hp,md,all⟩ := ps u
  have h := all 0
  simp only [Nat.mul_zero,Nat.zero_add,pow_one] at h
  have big := h.tracks.high
  exact compatible law h.tracks (find p gt hp md (by omega))

#print axioms phaseAt
#print axioms requiredOn
#print axioms compatible
#print axioms collisionTest
end
end BCert.BitScan
