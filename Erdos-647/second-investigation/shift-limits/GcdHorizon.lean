import FormalConjectures.ErdosProblems.«647»

/-! Exact reduction of the Erdős–Selfridge condition to shifts below the
maximum divisor count in their corresponding gcd classes. -/

open ArithmeticFunction.sigma

namespace GcdHorizon

private theorem same_class {n k w : ℕ} (hw : w ∣ n) (hk : k ≤ n) :
    (n-k).gcd w = k.gcd w := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
    have hn := (Nat.gcd_dvd_right (n-k) w).trans hw
    have hd := Nat.dvd_sub hn (Nat.gcd_dvd_left (n-k) w)
    rwa [show n - (n-k) = k by omega] at hd
  · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right ..)
    exact Nat.dvd_sub ((Nat.gcd_dvd_right k w).trans hw) (Nat.gcd_dvd_left k w)

/-- Any certified table of upper bounds on divisor counts, indexed by gcd
with w, reduces the exact original condition to the listed shifts. -/
theorem target_iff_listed {n w X : ℕ} (hn : 0 < n) (hw : w ∣ n) (hX : n ≤ X)
    (cap : ℕ → ℕ) (bounded : ∀ m : ℕ, 0 < m → m ≤ X → m.divisors.card ≤ cap (m.gcd w)) :
    (⨆ m : Fin n, (m : ℕ) + σ 0 m) ≤ n + 2 ↔
    ∀ k : ℕ, 0 < k → k < n → k + 3 ≤ cap (k.gcd w) → (n-k).divisors.card ≤ k+2 := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro target k hk hkn _
    let m : Fin n := ⟨n-k, by omega⟩
    let f (i : Fin n) := (i : ℕ) + σ 0 i
    have upper := (le_ciSup (f := f) (Set.finite_range f).bddAbove m).trans target
    change n-k + σ 0 (n-k) ≤ n+2 at upper
    rw [ArithmeticFunction.sigma_zero_apply] at upper
    omega
  · intro listed
    apply ciSup_le
    intro m
    by_cases zero : (m : ℕ) = 0
    · simp [zero]
    · let k := n - m.val
      have hpos : 0 < k := Nat.sub_pos_of_lt m.isLt
      have hkn : k < n := by dsimp [k]; omega
      have hm : n-k = m.val := by dsimp [k]; omega
      have bound := bounded m.val (by omega) (m.isLt.le.trans hX)
      have eq := same_class hw hkn.le
      rw [hm] at eq
      rw [eq] at bound
      have hτ : m.val.divisors.card ≤ k+2 := by
        by_cases hard : k+3 ≤ cap (k.gcd w)
        · simpa [hm] using listed k hpos hkn hard
        · omega
      rw [ArithmeticFunction.sigma_zero_apply]
      omega

end GcdHorizon

#print axioms GcdHorizon.target_iff_listed
