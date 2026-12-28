import CoreHistory
import AllSeeds

/-!
A simultaneous state bound for every finite seed. It applies directly to
the hereditary extension tests, with no fixed limit on the size of a seed.
-/
namespace BCert.CoreBox
open Multiset
variable {b : List ℕ} {M : ℕ}

theorem closed (bound : ∀ a ∈ b, a ≤ M) : Closed (box b) M := by
  refine ⟨fun _ hs => bounds bound hs,?_⟩
  rintro s hs t ⟨a,c,sel,_,le,rfl⟩
  have m : a ∈ s := mem_of_le sel (by simp)
  have hit := shrink hs m (show a-c ≤ a by omega)
  rw [put] at hit
  split at hit <;> split <;> first | exact hit | omega

theorem sublists {c : List ℕ} (pos : ∀ a ∈ b, 0 < a) (sub : c.Sublist b) :
    (↑c : Pos) ∈ box b := by
  induction sub with
  | slnil => simp [box]
  | @cons l₁ l₂ a _ ih =>
    exact slot.mpr ⟨0,by omega,_,ih (fun j h => pos _ (by simp [h])),rfl⟩
  | @cons_cons l₁ l₂ a _ ih =>
    refine slot.mpr ⟨a,le_rfl,_,ih (fun j h => pos _ (by simp [h])),?_⟩
    rw [put,if_neg (pos a (by simp)).ne']
    rfl

/-- The common bound on the last transient index plus one period.
    Only fresh positive additions beyond the given M are classified. -/
theorem seedBound (pos : ∀ a ∈ b, 0 < a) (nd : b.Nodup)
    (bound : ∀ a ∈ b, a ≤ M) :
    ∃ i p : ℕ, i+p ≤ 2^((b.map Nat.succ).prod*M) ∧ 0 < p ∧
      ∀ n : ℕ, M < n → i < n →
        (Good (members ((n+p)::b)) ↔ Good (members (n::b))) := by
  obtain ⟨L,law⟩ := exists_game
  obtain ⟨i,p,le,pp,step⟩ := period law (closed bound) (by decide : 0 < 1)
  have sizes := Nat.mul_le_mul_right M (size b)
  refine ⟨i,p,le.trans (Nat.pow_le_pow_right (by decide) sizes),pp,?_⟩
  intro n big ni
  have fresh : n ∉ b := fun h => (not_le_of_gt big) (bound n h)
  have fresh' : n+p ∉ b := fun h => (not_le_of_gt (by omega : M < n+p)) (bound (n+p) h)
  rw [extension_tests law b nd fresh',extension_tests law b nd fresh]
  apply and_congr_right'
  apply forall_congr'
  intro c
  apply imp_congr_right
  intro h
  have hit := step n ni _ (sublists pos (List.mem_sublists.mp h))
  rw [one_mul,one_mul] at hit
  exact hit

#print axioms seedBound
end BCert.CoreBox
