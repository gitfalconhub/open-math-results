import SeventyExact
import ScaledTests

/- Scaling works on the common grid. Other heaps in a containing set
   are allowed to lie outside the grid. -/
namespace BCert

theorem scaled_members {k : ℕ} (hk : 0<k) {xs : List ℕ} (nd : xs.Nodup) :
    Good (members (xs.map (k * ·))) ↔ Good (members xs) := by
  obtain ⟨L,law⟩ := exists_game
  have inj : Function.Injective (k * ·) := fun _ _ h => Nat.mul_left_cancel hk h
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have off : k*x ∉ xs.map (k * ·) := by
      intro h
      obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
      exact fresh ((inj eq) ▸ hz)
    rw [List.map_cons,extension_tests law _ (nd.map inj) off,
      extension_tests law _ nd fresh,List.sublists_map]
    refine and_congr (ih nd) ?_
    constructor
    · intro g c hc
      exact (BacherScaling.scale_iff hk law (↑(x::c))).mp (g _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
    intro g t ht
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
    exact (BacherScaling.scale_iff hk law (↑(x::c))).mpr (g _ hc)

namespace Seventy
variable {S : Set ℕ} {k n : ℕ}

theorem scaled_four (hk : 0 < k) (hi : 24 < n) :
    Good (members [k*n,k*24,k*4,k*3]) ↔ n%48=0 ∧ n≤3360 :=
  (scaled_members hk (xs:=[n,24,4,3]) (by simp;omega)).trans (exact_four hi)

private theorem part {xs : List ℕ} (good : Good S) (sub : ∀ u ∈ xs, u ∈ S) :
    Good (members xs) := by
  intro L law U ne inc
  exact good L law U ne (fun _ h => sub _ (inc h))

private theorem pair_bad {i j : ℕ} (pj : 0<j) (hi : j < i) (eq : i=3*j) :
    ¬Good (members [i,j]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [Tests.two law hi,eq,Nat.mul_comm]
  have h := PairWindow.scaled_pair law pj (by decide : 0 < 3)
  rw [Nat.mul_comm 3 j] at h
  rw [PairWindow.swap,h]
  decide

private theorem no_adjacent {j : ℕ} (pj : 0 < j) :
    ¬Good (members [3*j,2*j]) := by
  obtain ⟨L,law⟩ := exists_game
  rw [Tests.two law (by omega : 2*j < 3*j),show 3*j=j+2*j by omega,
      PairWindow.subtract law j (2*j) pj (by omega)]
  have h := PairWindow.scaled_pair law pj (by decide : 0 < 2)
  exact fun no => no (h.mpr rfl)

def Allowed (n : ℕ) : Prop :=
  n=3 ∨ n=4 ∨ n=24 ∨ (n%48=0 ∧ n≤3360)

/-- Include earlier possible additions, even if the seed was not the
    first three elements selected. -/
theorem classify (hn : 0 < n) : Good (members [n,24,4,3]) ↔ Allowed n := by
  by_cases hi : 24 < n
  · rw [exact_four hi,Allowed]
    omega
  by_cases named : n=3 ∨ n=4 ∨ n=24
  · refine iff_of_true ?_ (by unfold Allowed; tauto)
    exact part (xs:=[n,24,4,3]) seed_good (by
      rcases named with rfl|rfl|rfl <;> simp [members])
  apply iff_of_false _ (by unfold Allowed;omega)
  intro good
  by_cases high : 4 < n
  · have g : Good (members [n,4,3]) := part good (by simp [members])
    have ok : n%24=0 ∨ n%24=16 :=
      (OddGood.Small.four (k:=1) (n:=n) (by decide) high).mp (by simpa using g)
    have e : n=16 := by omega
    subst n
    exact no_adjacent (j:=8) (by decide) (part good (by simp [members]))
  have small : n=1 ∨ n=2 := by omega
  rcases small with rfl|rfl
  · exact pair_bad (i:=3) (j:=1) (by decide) (by decide) rfl
      (part good (by simp [members]))
  exact no_adjacent (j:=1) (by decide) (part good (by simp [members]))

theorem filter (good : Good S) (hk : 0 < k) (ha : k*3 ∈ S) (hb : k*4 ∈ S)
    (hc : k*24 ∈ S) (hn : 0<n) (hit : k*n ∈ S) : Allowed n := by
  by_cases m : n=3 ∨ n=4 ∨ n=24
  · unfold Allowed; tauto
  have g : Good (members [k*n,k*24,k*4,k*3]) := part good (by simp [hit,hc,hb,ha])
  apply (classify hn).mp
  exact (scaled_members hk (xs:=[n,24,4,3]) (by simp;omega)).mp g

theorem finite (good : Good S) (ha : 3 ∈ S) (hb : 4 ∈ S) (hc : 24 ∈ S) :
    S.Finite := by
  apply (Set.finite_Iic (3360 : ℕ)).subset
  intro n hn
  change n ≤ 3360
  by_cases h : 0<n
  · have F := filter good (k:=1) (n:=n) (by decide) ha hb hc h (by simpa using hn)
    unfold Allowed at F
    omega
  omega

#print axioms BCert.scaled_members
#print axioms scaled_four
#print axioms classify
#print axioms filter
#print axioms finite
end Seventy
end BCert
