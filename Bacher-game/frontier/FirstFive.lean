import FiveChain
import ReplyTable

/-!
Adjoining the unit after scaling {1,2,4,8} first fails among positive
even scales at x = 8. This is a small example inside the five-pile
reduction. Its finite certificate is kept separate from that reduction.
-/
namespace BCert.Chain
open Replies Strategy

private def propose : Replies.Table := Id.run do
  let mut b : Replies.Table := ∅
  for i in [1:49] do
    for j in [0:min i 32 + 1] do
      for k in [0:min j 16 + 1] do
        for l in [0:min k 8 + 1] do
          for m in [0:min l 1 + 1] do
            let s := [i,j,k,l,m].filter (fun x => decide (0<x))
            if (children s).all (fun q => !(b.contains (canonical q))) then
              b := b.insert s
  return b

/-- A single closed finite certificate, independent of ShortOffsets. -/
private theorem tested :
    (closedTable propose && allPass propose [16,8,4,2,1] &&
      allPass propose [32,16,8,4,1] && allPass propose [48,24,12,6,1] &&
      propose.contains [48,32,16,8,1]) = true := by
  native_decide

theorem threeSuccesses :
    Good (members [16,8,4,2,1]) ∧ Good (members [32,16,8,4,1]) ∧
    Good (members [48,24,12,6,1]) ∧ Loses [48,32,16,8,1] := by
  have h := tested
  simp only [Bool.and_eq_true,Std.HashSet.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨closed,h₂⟩,h₄⟩,h₆⟩,target⟩ := h
  exact ⟨all_correct closed (by decide) h₂, all_correct closed (by decide) h₄,
    all_correct closed (by decide) h₆, correct closed target⟩

theorem firstProper {d : ℕ} (pd : 0<d) {U : Set ℕ}
    (inc : U ⊂ members [64*d,32*d,16*d,8*d,d]) : Good U := by
  have h := fiveProper pd (by decide : 0<1) (by decide : 8%2=0)
    (Or.inl (by decide)) (U:=U)
  apply h
  rw [show 8*1*d*8=64*d by ring, show 4*d*8=32*d by ring,
    show 2*d*8=16*d by ring, show d*8=8*d by ring]
  exact inc

theorem firstFailure {d : ℕ} (pd : 0<d) :
    ¬Good (members [64*d,32*d,16*d,8*d,d]) := by
  intro good
  obtain ⟨L,law⟩ := exists_game
  have full := needed good (by simp;omega) (List.Sublist.refl _) (by simp) L law
  have scaled := (BacherScaling.scale_iff pd law
    (64 ::ₘ 32 ::ₘ 16 ::ₘ 8 ::ₘ 1 ::ₘ 0)).mp (by
      change d*64 ::ₘ d*32 ::ₘ d*16 ::ₘ d*8 ::ₘ d*1 ::ₘ 0 ∈ L
      rw [Nat.mul_comm d 64,Nat.mul_comm d 32,Nat.mul_comm d 16,Nat.mul_comm d 8,
        Nat.mul_one]
      exact full)
  have mv : Move (↑[64,32,16,8,1] : Pos) ↑[48,32,16,8,1] :=
    (move_iff _ (by decide) _).mpr ⟨[48,32,16,8,1],by decide,rfl⟩
  exact (law _).mp scaled _ mv (threeSuccesses.2.2.2 L law)

#print axioms threeSuccesses
#print axioms firstProper
#print axioms firstFailure
end BCert.Chain
