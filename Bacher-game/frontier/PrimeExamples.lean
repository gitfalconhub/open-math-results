import Partners
import TableProof

/-!
A small application using the existing certified table. The general
proofs in Partners and CommonPrime are independent of these lookups.
-/
namespace BCert.Row12.UnitRows
open Progression

private def witness (k : ℕ) : ℕ := if k=17 then 3 else 1

private def bit (k r : ℕ) : Bool :=
  readAt table [4*k,2,1] (4*spot 1 k r) == some true

private def passes (k : ℕ) : Bool :=
  let r:=witness k
  decide (0<r ∧ r<k ∧ r%2=1 ∧ r.Coprime k) && bit k r && bit k (2*k-r)

private def indices := [5,7,9,11,13,15,17]

private theorem certificate : indices.all passes = true := by native_decide

private theorem sample {L : Set Pos} (law : IsPSet L) {k r : ℕ} (h : bit k r = true) :
    Probe L 1 k r := by
  simp only [bit,beq_iff_eq] at h
  have yes := (sound law table_valid _ _ _ _ rfl h).mpr rfl
  rw [Probe,Nat.one_mul,Nat.one_mul]
  rw [spot,Nat.one_mul] at yes
  exact yes

theorem smallMirrors {L : Set Pos} (law : IsPSet L) {k : ℕ}
    (odd : k%2=1) (lo : 5≤k) (hi : k≤17) : Mirror L 1 k := by
  have mem : k ∈ indices := by simp [indices];omega
  have h := List.all_eq_true.mp certificate k mem
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨pos,lt,o,u⟩,a⟩,b⟩ := h
  exact ⟨_,pos,lt,o,u,sample law a,sample law b⟩

theorem smallPartners {k : ℕ} (odd : k%2=1) (lo : 5≤k) (hi : k≤17) : Partner k := by
  obtain ⟨L,law⟩ := exists_game
  exact partner_of_hit law (by omega) (hit_of_mirror law (smallMirrors law odd lo hi))

/-- The six partners can be met with the same arbitrarily large prime. -/
theorem sixTogether (b : ℕ) :
    ∃ q > b, q.Prime ∧ ∀ k∈({5,7,9,11,13,17} : Finset ℕ), k<q ∧
      Good (members [4*q,4*k,2,1]) := by
  refine mergePartners _ (by decide) ?_ b
  intro k hk
  simp at hk
  refine ⟨by omega,smallPartners (by omega) (by omega) (by omega)⟩

#print axioms smallMirrors
#print axioms smallPartners
#print axioms sixTogether
end BCert.Row12.UnitRows
