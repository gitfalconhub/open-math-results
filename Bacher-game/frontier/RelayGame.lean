import HeapTriangle
import SecondGame
import RelayMixed
namespace BCert.CrossLag
open Row12 Row12.Warm Row12.Triangle
variable {L : Set Pos} {b m i j : ℕ}

def threshold (b : ℕ) := b^2+b+1

theorem smallBound (ev : b%2=0) (le : i ≤ b) : T i ≤ threshold b := by
  unfold T threshold
  split
  · have hi : i+1 ≤ b := by omega
    have := Nat.pow_le_pow_left hi 2
    omega
  · have := Nat.pow_le_pow_left le 2
    omega

theorem settledBox (law : IsPSet L) (ev : b%2=0) (pos : 2 ≤ b)
    (size : threshold b ≤ m) : Box (field L) b m := by
  have sm : b < m := by unfold threshold at size;omega
  have stable : ∀ {s t : ℕ}, m ≤ s → s < t → t-s ≤ b → Phase L (t-s) s :=
    fun high gt near => tail law (by omega) (le_trans (smallBound ev near) (by omega))
  refine ⟨sm,by omega,fun hi hj => edgeE law hi hj,fun hi hj => edgeD law hi hj,
    fun hi hj up => bandH law hi hj.le up,?_,?_,?_⟩
  · intro s t high gt near odd even
    have a := stable high gt near
    rw [Phase,if_pos (by omega)] at a
    exact a.1.mpr odd
  · intro s t high gt near odd
    have a := stable high gt near
    by_cases u : (t-s)%2=1
    · rw [Phase,if_pos u] at a
      exact ⟨fun h => by have := a.1.mp h;omega,a.2.2⟩
    · rw [Phase,if_neg u,if_pos (by omega)] at a
      exact ⟨a.1,a.2.2⟩
  · intro s t high gt near h
    have a := stable high gt near
    by_cases u : (t-s)%2=1
    · rw [Phase,if_pos u] at a
      exact (a.2.2 h).elim
    rw [Phase,if_neg u] at a
    split at a
    · exact a.1
    · exact (a.2.1.mp h).2

theorem backwards (law : IsPSet L) (hi : 0 < i) (ei : i%2=0) (ej : j%2=0)
    (h : T i ≤ j) (u : ℕ) :
    E L i (j+i*(2*u+1)) ↔ ¬E L i j := by
  have first := tail law hi (by omega : T i ≤ j+i)
  rw [Phase,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel] at first
  induction u with
  | zero => simpa using first.1
  | succ u ih =>
    have e : j+i*(2*(u+1)+1) = (j+i*(2*u+1))+2*i := by ring
    rw [e]
    exact (Row12.shifts law hi (by omega : T i ≤ j+i*(2*u+1))).1.trans ih

theorem mixedAt (law : IsPSet L) (hi : 0 < i) (ei : i%2=0) (ej : j%2=0)
    (h : T i ≤ j) (odd : j/i%2=1) (off : ¬E L i j) : H L i j := by
  have a := tail law hi h
  rw [Phase,if_neg (by omega),if_neg (by omega)] at a
  exact a.2.1.mpr ⟨odd,off⟩

#print axioms smallBound
#print axioms settledBox
#print axioms backwards
#print axioms mixedAt
end BCert.CrossLag
