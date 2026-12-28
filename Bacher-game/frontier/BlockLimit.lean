import BlockModes
namespace BCert.Box
open Finset
noncomputable section

variable {L : ℕ}
theorem BlockBounds.relax {p d H K h k : ℕ} {x : ℕ → Fin L → ℂ}
    (a : BlockBounds p d H K x) (hh : h ≤ H) (hk : k ≤ K) (pos : 0 < k) :
    BlockBounds p d h k x := by
  intro u f nz
  exact (a u (fun i => by have v := f i;omega) nz).trans
    (one_div_le_one_div_of_le (by exact_mod_cast pos) (by exact_mod_cast hk))

def Fades (f : VectorTest L) :=
  ∀ ε : ℝ, 0 < ε → ∃ H K : ℕ, 0 < K ∧
    ∀ (p d : ℕ), 0 < p → ∀ x : ℕ → Fin L → ℂ, (∀ t i, ‖x t i‖=1) →
      BlockBounds p d H K x → ‖pool p d (fun t => f (x t))‖ ≤ ε

theorem Waves.fades {f : VectorTest L} (m : Waves Changed f) : Fades f := by
  induction m with
  | zero =>
    intro ε ep
    refine ⟨0,1,by decide,?_⟩
    intro p d hp x _ _
    rw [fixed hp,norm_zero]
    exact ep.le
  | @atom a mem =>
    intro ε ep
    obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
    have kp : 0 < (K : ℝ) := lt_trans (by positivity) hK
    have k : 0 < K := by exact_mod_cast kp
    let R := (univ : Finset (Fin L)).sup fun i => (a i).natAbs
    have sz (i : Fin L) : (a i).natAbs ≤ R :=
      Finset.le_sup (f := fun j => (a j).natAbs) (mem_univ i)
    refine ⟨R,K,k,?_⟩
    intro p d hp x _ h
    apply (h a (fun i => by have v := sz i;omega) mem).trans
    rw [div_le_iff₀ kp,mul_comm]
    exact ((div_lt_iff₀ ep).mp hK).le
  | @add f g _ _ hf hg =>
    intro ε ep
    obtain ⟨u,i,pi,a⟩ := hf (ε/2) (by positivity)
    obtain ⟨v,j,pj,b⟩ := hg (ε/2) (by positivity)
    refine ⟨u+v,i+j,by omega,?_⟩
    intro p d hp x hx h
    have e := a p d hp x hx (h.relax (by omega) (by omega) pi)
    have r := b p d hp x hx (h.relax (by omega) (by omega) pj)
    rw [pool_add]
    exact (norm_add_le _ _).trans (by linarith)
  | @scale f z _ ih =>
    intro ε ep
    obtain ⟨u,i,pi,a⟩ := ih (ε/(‖z‖+1)) (by positivity)
    refine ⟨u,i,pi,?_⟩
    intro p d hp x hx h
    have e := a p d hp x hx h
    have a' := (le_div_iff₀ (by positivity : 0 < ‖z‖+1)).mp e
    rw [complex_mul_pool,norm_mul]
    linarith [norm_nonneg (pool p d (fun t => f (x t)))]
  | eqOn _ e ih =>
    intro ε ep
    obtain ⟨u,i,pi,a⟩ := ih ε ep
    refine ⟨u,i,pi,?_⟩
    intro p d hp x hx h
    simp_rw [← e (x _) (hx _)]
    exact a p d hp x hx h

#print axioms Waves.fades
end
end BCert.Box
