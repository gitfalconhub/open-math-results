import Modes

namespace BCert.Box
open Finset
noncomputable section

/-- A test involves only the nonzero frequencies in a finite square. -/
def Bounds (p d H K : ℕ) (x y : ℕ → ℂ) :=
  ∀ a b : ℤ, - (H : ℤ) ≤ a → a ≤ (H : ℤ) → - (H : ℤ) ≤ b → b ≤ (H : ℤ) →
    (a ≠ 0 ∨ b ≠ 0) →
    ‖pool p d (fun t => x t ^ a * y t ^ b)‖ ≤ (1:ℝ)/K

theorem Bounds.relax {p d H K h k : ℕ} {x y : ℕ → ℂ} (a : Bounds p d H K x y)
    (hh : h ≤ H) (hk : k ≤ K) (pos : 0 < k) : Bounds p d h k x y := by
  intro u v h1 h2 h3 h4 nz
  exact (a u v (by omega) (by omega) (by omega) (by omega) nz).trans
    (one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast hk))

def Tiny (f : Test) :=
  ∀ ε : ℝ, 0 < ε → ∃ H K : ℕ, 0 < K ∧
    ∀ (p d : ℕ), 0 < p → ∀ x y : ℕ → ℂ, (∀ t, ‖x t‖=1) → (∀ t, ‖y t‖=1) →
      Bounds p d H K x y → ‖pool p d (fun t => f (x t) (y t))‖ ≤ ε

theorem complex_mul_pool {p : ℕ} (d : ℕ) (z : ℂ) (f : ℕ → ℂ) :
    pool p d (fun t => z * f t) = z * pool p d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => simp only [pool,ih,mul_expect]

theorem Modes.tiny {f : Test} (m : Modes Nonzero f) : Tiny f := by
  induction m with
  | zero =>
    intro ε ep
    refine ⟨0,1,by decide,?_⟩
    intro p d hp x y _ _ _
    rw [fixed hp,norm_zero]
    exact ep.le
  | @atom a b mem =>
    intro ε ep
    obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
    have kp : 0 < (K : ℝ) := lt_trans (by positivity) hK
    have k : 0 < K := by exact_mod_cast kp
    refine ⟨a.natAbs+b.natAbs,K,k,?_⟩
    intro p d hp x y _ _ h
    apply (h a b (by omega) (by omega) (by omega) (by omega) mem).trans
    rw [div_le_iff₀ kp,mul_comm]
    exact ((div_lt_iff₀ ep).mp hK).le
  | @add f g _ _ hf hg =>
    intro ε ep
    obtain ⟨u,i,pi,a⟩ := hf (ε/2) (by positivity)
    obtain ⟨v,j,pj,b⟩ := hg (ε/2) (by positivity)
    refine ⟨u+v,i+j,by omega,?_⟩
    intro p d hp x y hx hy h
    have e := a p d hp x y hx hy (h.relax (by omega) (by omega) pi)
    have r := b p d hp x y hx hy (h.relax (by omega) (by omega) pj)
    rw [pool_add]
    exact (norm_add_le _ _).trans (by linarith)
  | @scale f z _ ih =>
    intro ε ep
    obtain ⟨u,i,pi,a⟩ := ih (ε/(‖z‖+1)) (by positivity)
    refine ⟨u,i,pi,?_⟩
    intro p d hp x y hx hy h
    have e := a p d hp x y hx hy h
    have a' := (le_div_iff₀ (by positivity : 0 < ‖z‖+1)).mp e
    rw [complex_mul_pool,norm_mul]
    linarith [norm_nonneg (pool p d (fun t => f (x t) (y t)))]
  | eqOn _ e ih =>
    intro ε ep
    obtain ⟨u,i,pi,a⟩ := ih ε ep
    refine ⟨u,i,pi,?_⟩
    intro p d hp x y hx hy h
    simp_rw [← e (x _) (y _) (hx _) (hy _)]
    exact a p d hp x y hx hy h

#print axioms Bounds.relax
#print axioms Modes.tiny
end
end BCert.Box
