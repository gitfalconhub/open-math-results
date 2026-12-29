import FlowBoth
import PinPacket

/-! Read the two differently scaled ordinary rows at marked coordinates. -/
namespace BCert.Row12.Neighbors
open Progression UnitRows PairWindow Falling
variable {L : Set Pos} {n d k r : ℕ}

theorem mismatch (law : IsPSet L) (pos : 0 < d) (odd : k%2=1) (mk : evenMark k r)
    (bad : ¬(Probe L 1 (d*k) (d*r) ↔ r%2=0)) :
    ∃ y, 0<y ∧ y%2=1 ∧ y ≡ r [MOD k] ∧ pair k y ∈ L ∧ Probe L d k y := by
  obtain ⟨pr,_,_,mark⟩ := mk.read law odd
  by_cases h : Probe L 1 (d*k) (d*r)
  · have bit : r%2=1 := by
      by_contra o
      exact bad (iff_of_true h (by omega))
    exact ⟨r,pr,bit,Nat.ModEq.rfl,mark.mpr bit,(rescale L d k r).mpr h⟩
  have bit : r%2=0 := by
    by_contra o
    exact bad (iff_of_false h o)
  have scaled := (toggle law (Nat.mul_pos pos (by omega : 0<k))
    (Nat.mul_pos pos pr)).2.mpr h
  rw [← Nat.mul_add] at scaled
  exact ⟨r+k,by omega,by omega,Nat.add_mod_right _ _,
    (toggle law (by omega) pr).1.mpr (fun x => by have := mark.mp x;omega),
    (rescale L d k (r+k)).mpr scaled⟩

/-- One extra unit condition per side keeps both indices available. -/
def Lower (n r : ℕ) : Prop := evenMark (2*n+1) r ∧ (r-1).Coprime (2*n+1)
def Upper (n r : ℕ) : Prop := evenMark n r ∧ (2*r+1).Coprime n

theorem lower (law : IsPSet L) (dry : Dry L n) (mk : Lower n r) :
    Probe L 1 (2*n+1) r ↔ r%2=0 := by
  by_contra h
  have bad : ¬(Probe L 1 (1*(2*n+1)) (1*r) ↔ r%2=0) := by simpa using h
  obtain ⟨y,p,o,e,t,g⟩ := mismatch law (by decide : 0<1) (by omega) mk.1 bad
  have one := mk.1.1
  have q : y-1 ≡ r-1 [MOD 2*n+1] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel p,Nat.sub_add_cancel one]
  have eq : 2*(y/2)+1=y := by omega
  have unit := q.gcd_eq.trans mk.2
  have dvd : y/2 ∣ y-1 := by rw [show y-1=2*(y/2) by omega];exact dvd_mul_left _ _
  apply dry.2.1
  refine ⟨y/2,y,Nat.Coprime.of_dvd_left dvd unit,?_,?_,p,o,t,g⟩
  · rw [eq]
    exact e.gcd_eq.trans mk.1.2.2.1
  change y ≡ 2*(y/2)+1 [MOD 2*n+1]
  rw [eq]

theorem upper (law : IsPSet L) (dry : Dry L n) (mk : Upper n r) :
    Probe L 1 (2*n) (2*r) ↔ r%2=0 := by
  by_contra h
  obtain ⟨y,p,o,e,t,g⟩ := mismatch law (by decide : 0<2) dry.1 mk.1 h
  exact dry.2.2 ⟨y,y,e.gcd_eq.trans mk.1.2.2.1,
    ((e.mul_left 2).add_right 1).gcd_eq.trans mk.2,Nat.ModEq.rfl,p,o,t,g⟩

#print axioms mismatch
#print axioms lower
#print axioms upper
end BCert.Row12.Neighbors
