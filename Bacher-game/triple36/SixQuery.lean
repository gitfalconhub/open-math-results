import SixPeriod
import AllSeeds
namespace BCert.Six
set_option maxHeartbeats 1000000
open Multiset

def Allows (z : ℕ) : Prop := 0<z ∧ z ∉ [18,3] ∧ Good (members [z,18,3])

def Triple (L : Set Pos) (z : ℕ) : Prop := (↑[z,18,3] : Pos) ∈ L

private theorem one {L : Set Pos} (law : IsPSet L) {z : ℕ} (hz : 0<z) :
    (↑[z] : Pos) ∈ L := by
  rw [law]
  intro t m
  obtain ⟨q,hq,_⟩ := (move_iff [z] (by simpa) t).mp m
  simp [children,picks] at hq

private theorem seed {L : Set Pos} (law : IsPSet L) : Good (members [18,3]) := by
  have empty : Good (members []) := by
    intro K _ U hn sub
    obtain ⟨x,hx⟩ := hn
    have := sub hx
    simp [members] at this
  have single : Good (members [3]) := by
    rw [extension_tests law [] (by simp) (by simp)]
    exact ⟨empty,by simpa using one law (by decide : 0<3)⟩
  rw [extension_tests law [3] (by decide) (by decide)]
  refine ⟨single,?_⟩
  intro t ht
  change t ∈ [[],[3]] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact one law (by decide)
  · exact (exact_row law (by decide : [3]∈keys) (by decide : 0<18)).mpr (by decide +kernel)

theorem triple_iff {L : Set Pos} (law : IsPSet L) {z : ℕ} (hz : 0<z) :
    Triple L z ↔ out false z=true :=
  exact_row law (by decide : [18,3]∈keys) hz

theorem allows_iff {z : ℕ} (hz : 0<z) : Allows z ↔ out true z=true := by
  obtain ⟨L,law⟩ := exists_game
  have h : [18,3].Nodup := by decide
  simp only [out,if_true,Bool.and_eq_true,←exact_row law (by decide : [3]∈keys) hz,
    ←exact_row law (by decide : [18]∈keys) hz,←exact_row law (by decide : [18,3]∈keys) hz]
  constructor
  · rintro ⟨_,fresh,g⟩
    have all := ((extension_tests law _ h fresh).mp g).2
    change ∀ c ∈ [[],[18],[3],[18,3]], (↑(z::c) : Pos) ∈ L at all
    exact ⟨⟨all _ (by simp),all _ (by simp)⟩,all _ (by simp)⟩
  · rintro ⟨⟨A,B⟩,C⟩
    have fresh : z ∉ [18,3] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl)
      · have := (exact_row law (by decide : [18]∈keys) (by decide : 0<18)).mp B
        exact (by decide +kernel : bit [18] 18 ≠ true) this
      · have := (exact_row law (by decide : [3]∈keys) (by decide : 0<3)).mp A
        exact (by decide +kernel : bit [3] 3 ≠ true) this
    refine ⟨hz,fresh,(extension_tests law _ h fresh).mpr ⟨seed law,?_⟩⟩
    intro t ht
    change t ∈ [[],[18],[3],[18,3]] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact one law hz
    · exact B
    · exact A
    · exact C

private theorem transfer (P : ℕ → Prop) (fresh : Bool)
    (correct : ∀ z > 0, P z ↔ out fresh z=true) {z m : ℕ} (hz : 0<z) :
    (P (z+m) ↔ P z) ↔ out fresh (z+m) = out fresh z := by
  rw [correct (z+m) (by omega),correct z hz]
  cases out fresh (z+m) <;> cases out fresh z <;> decide

theorem least (P : ℕ → Prop) (fresh : Bool)
    (correct : ∀ z > 0, P z ↔ out fresh z=true) (m : ℕ) :
    (∃ N, ∀ z ≥ N, P (z+m) ↔ P z) ↔ 144 ∣ m := by
  rw [←out_period fresh]
  constructor
  · rintro ⟨N,h⟩
    exact ⟨N+1, fun z hz => (transfer _ _ correct (by omega : 0<z)).mp (h z (by omega))⟩
  · rintro ⟨N,h⟩
    exact ⟨N+1, fun z hz => (transfer _ _ correct (by omega : 0<z)).mpr (h z (by omega))⟩

theorem leastStart (P : ℕ → Prop) (fresh : Bool)
    (correct : ∀ z > 0, P z ↔ out fresh z=true) (T : ℕ) :
    (∀ z ≥ T, P (z+144) ↔ P z) ↔ start fresh ≤ T := by
  have b := bounds fresh
  constructor
  · intro h
    by_contra low
    have bad := h (start fresh-1) (by omega)
    exact (initial fresh).2 ((transfer _ _ correct (by omega : 0<start fresh-1)).mp bad)
  · intro high z hz
    exact (transfer _ _ correct (by omega : 0<z)).mpr ((threshold fresh T).mpr high z hz)

theorem triple_period {L : Set Pos} (law : IsPSet L) (m : ℕ) :
    (∃ N, ∀ z ≥ N, Triple L (z+m) ↔ Triple L z) ↔ 144 ∣ m :=
  least _ false (fun _ h => triple_iff law h) m

theorem fresh_period (m : ℕ) :
    (∃ N, ∀ z ≥ N, Allows (z+m) ↔ Allows z) ↔ 144 ∣ m :=
  least _ true (fun _ h => allows_iff h) m

theorem triple_start {L : Set Pos} (law : IsPSet L) (T : ℕ) :
    (∀ z ≥ T, Triple L (z+144) ↔ Triple L z) ↔ 78 ≤ T :=
  leastStart _ false (fun _ h => triple_iff law h) T

theorem fresh_start (T : ℕ) : (∀ z ≥ T, Allows (z+144) ↔ Allows z) ↔ 60 ≤ T :=
  leastStart _ true (fun _ h => allows_iff h) T

theorem witnesses (k : ℕ) :
    ¬Allows (89+144*k) ∧ Allows (161+144*k) := by
  rw [allows_iff (by omega : 0<89+144*k),allows_iff (by omega : 0<161+144*k),
    shifts _ _ (by decide : start true ≤ 89),shifts _ _ (by decide : start true ≤ 161)]
  decide +kernel

#print axioms triple_period
#print axioms fresh_period
#print axioms triple_start
#print axioms fresh_start
#print axioms witnesses
end BCert.Six
