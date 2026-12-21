import SixRows
namespace BCert.Six
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- The triple bit alone (false), or all three nontrivial tests for a
    fresh addition to the pair (true). -/
def out (fresh : Bool) (z : ℕ) : Bool :=
  if fresh then bit [3] z && bit [18] z && bit [18,3] z
  else bit [18,3] z

def start (fresh : Bool) : ℕ := if fresh then 60 else 78

theorem initial (fresh : Bool) :
    ((List.range' (start fresh) 20).all fun z => out fresh (z+144) == out fresh z) = true ∧
    out fresh (start fresh-1+144) ≠ out fresh (start fresh-1) := by
  cases fresh <;> decide +kernel

theorem differences (fresh : Bool) :
    ((List.range' 1 143).all fun r =>
      (List.range' 79 144).any fun z => out fresh (z+r) != out fresh z) = true := by
  cases fresh <;> decide +kernel

theorem bounds (fresh : Bool) : 60 ≤ start fresh ∧ start fresh ≤ 78 := by
  cases fresh <;> decide

theorem shift (fresh : Bool) (z : ℕ) (hz : start fresh ≤ z) :
    out fresh (z+144) = out fresh z := by
  by_cases lt : z<79
  · have b := bounds fresh
    exact beq_iff_eq.mp (List.all_eq_true.mp (initial fresh).1 z (memRange hz (by omega)))
  · unfold out
    rw [bit_shift _ (by omega : 79≤z), bit_shift _ (by omega : 79≤z), bit_shift _ (by omega : 79≤z)]

theorem shifts (fresh : Bool) (z : ℕ) (hz : start fresh ≤ z) (k : ℕ) :
    out fresh (z+144*k) = out fresh z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,shift _ _ (by omega),ih]

theorem out_period (fresh : Bool) (m : ℕ) :
    (∃ N, ∀ z ≥ N, out fresh (z+m) = out fresh z) ↔ 144 ∣ m := by
  constructor
  · rintro ⟨N,H⟩
    by_contra no
    have hm : 0<m%144 := by omega
    have D := List.all_eq_true.mp (differences fresh) (m%144) (memRange hm (by omega))
    obtain ⟨z,hz,ne⟩ := List.any_eq_true.mp D
    obtain ⟨t,_,e⟩ := List.mem_range'.mp hz
    have b := bounds fresh
    have high : start fresh ≤ z := by simp at e;omega
    have eq := H (z+144*N) (by omega)
    rw [show z+144*N+m=z+m%144+144*(N+m/144) by omega,
      shifts _ _ (by omega),shifts _ _ high] at eq
    simp [eq] at ne
  · rintro ⟨k,rfl⟩
    exact ⟨start fresh,fun z hz => shifts fresh z hz k⟩

theorem threshold (fresh : Bool) (T : ℕ) :
    (∀ z ≥ T, out fresh (z+144) = out fresh z) ↔ start fresh ≤ T := by
  constructor
  · intro H
    by_contra low
    exact (initial fresh).2 (H (start fresh-1) (by omega))
  · exact fun b z hz => shift _ _ (le_trans b hz)

#print axioms out_period
#print axioms threshold
end BCert.Six
