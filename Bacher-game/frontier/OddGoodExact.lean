import OddGoodExamples
import OddGoodPeriod

namespace BCert.OddGood
open PairWindow (pair)
variable {k b d : ℕ}

/-- The odd partner row b≡1 mod 6 cannot itself start a good pair. -/
theorem no_upper (hk : 0<k) (hb : b%6=1) :
    ¬Good (members [k*b,k*3]) := by
  obtain ⟨L,law⟩ := exists_game
  have f : k*b≠k*3 := fun e => by have := Nat.mul_left_cancel hk e;omega
  intro good
  rw [extension_tests law [k*3] (by simp) (by simp [f]),List.sublists_singleton] at good
  have p : pair (k*b) (k*3) ∈ L := good.2 [k*3] (by simp)
  have q : pair b 3 ∈ L := (BacherScaling.scale_iff hk law (pair b 3)).mp p
  have one := (PairWindow.pair_same law (by decide : 0<3) (by omega : 0<b)
    (by decide : 0<1) hb).mp q
  rw [PairWindow.swap] at one
  exact (PairWindow.subtract law 2 1 (by decide) (by decide)).mp one
    ((PairWindow.subtract law 1 1 (by decide) (by decide)).mpr
      (PairWindow.diag law 1 (by decide)))

namespace Small
theorem least (hk : 0<k) (hd : EvenRow d) (p : ℕ) :
    (∃ N, ∀ n≥N, Good (members [k*(n+p),k*d,k*3]) ↔
      Good (members [k*n,k*d,k*3])) ↔ 6*d ∣ p := by
  obtain ⟨L,law⟩ := exists_game
  have mod4 : d%6=4 := by unfold EvenRow at hd;omega
  have step (n : ℕ) (hn : d<n) : Pass k d (n+6*d) ↔ Pass k d n := by
    unfold Pass
    rcases hd with rfl|rfl|rfl
    · rw [four hk (by omega : 4<n+6*4),four hk hn,show 6*4=24 by decide,Nat.add_mod_right]
    · rw [ten hk (by omega : 10<n+6*10),ten hk hn,show 6*10=60 by decide,Nat.add_mod_right]
    · rw [sixteen hk (by omega : 16<n+6*16),sixteen hk hn,show 6*16=96 by decide,Nat.add_mod_right]
  have hit : Pass k d (6*d) := by
    unfold Pass
    rcases hd with rfl|rfl|rfl
    · exact (four hk (by decide : 4<6*4)).mpr (by decide)
    · exact (ten hk (by decide : 10<6*10)).mpr (by decide)
    · exact (sixteen hk (by decide : 16<6*16)).mpr (by decide)
  exact least_from_aligned law hk mod4 le_rfl step (by omega) (dvd_refl _) hit p

#print axioms least
end Small
#print axioms no_upper
end BCert.OddGood
