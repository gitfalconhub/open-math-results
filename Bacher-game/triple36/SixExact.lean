import SixQuery

namespace BCert.Six

set_option maxHeartbeats 0
set_option maxRecDepth 8192

def residues : List ℕ :=
  [0,10,17,23,24,30,36,46,59,60,65,66,72,82,96,102,108,118,132,138]

/-- At positive arguments the exceptions are an extra 29 and exclusions 17,23,59. -/
def formula (z : ℕ) : Prop :=
  z=29 ∨ (z≠17 ∧ z≠23 ∧ z≠59 ∧ z%144 ∈ residues)
instance (z : ℕ) : Decidable (formula z) := by unfold formula; infer_instance

theorem residue_check :
    ((List.range' 1 203).all (fun z => out true z == decide (formula z))) = true := by
  decide +kernel

theorem explicit_fresh (z : ℕ) (hz : 0<z) : Allows z ↔ formula z := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    by_cases small : z≤203
    · rw [allows_iff hz,beq_iff_eq.mp (List.all_eq_true.mp residue_check z (memRange hz (by omega))),
        decide_eq_true_eq]
    let u := z-144
    have big : 60≤u := by dsimp [u];omega
    have eq : z=u+144 := by dsimp [u];omega
    have B := ih u (by omega) (by omega)
    rw [eq,(fresh_start 60).mpr le_rfl u big,B]
    unfold formula
    rw [Nat.add_mod_right]
    simp [show u≠29 by omega,show u≠17 by omega,show u≠23 by omega,show u≠59 by omega]

theorem counterexample {L : Set Pos} (law : IsPSet L) (k : ℕ) :
    (↑[89+144*k,3] : Pos) ∈ L ∧ (↑[89+144*k,18] : Pos) ∈ L ∧
    (↑[161+144*k,3] : Pos) ∈ L ∧ (↑[161+144*k,18] : Pos) ∈ L ∧
    ¬Triple L (89+144*k) ∧ Triple L (161+144*k) := by
  have stable (c : List ℕ) (z : ℕ) (h : 79≤z) :
      bit c (z+144*k) = bit c z := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,bit_shift _ (by omega),ih]
  have a : 0<89+144*k := by omega
  have b : 0<161+144*k := by omega
  have h3 : [3] ∈ keys := by decide
  have h18 : [18] ∈ keys := by decide
  rw [exact_row law h3 a, exact_row law h18 a, exact_row law h3 b, exact_row law h18 b,
    triple_iff law a,triple_iff law b,shifts _ _ (by decide : start false ≤ 89),
    shifts _ _ (by decide : start false ≤ 161),stable _ _ (by decide : 79≤89),
    stable _ _ (by decide : 79≤89),stable _ _ (by decide : 79≤161),stable _ _ (by decide : 79≤161)]
  decide +kernel

#print axioms explicit_fresh
#print axioms counterexample
end BCert.Six
