import ArityLimit
import Mathlib.Data.Nat.Factorization.Basic

/-! Classification of the finite-support branch of the profinite pair test.
The support consists of primes at which at least one prime-power residue
is nonzero. No p-adic or topological imports are required. -/
namespace BCert.Residues
open PairWindow (pair)
variable {ξ : Residues} {p m n x : ℕ}

/-- The phase is zero modulo m. Only positive moduli are used below. -/
def Divides (ξ : Residues) (m : ℕ) : Prop := m ∣ ξ.val m

/-- Primes with nonzero p-adic component. -/
def support (ξ : Residues) : Set ℕ := {p | p.Prime ∧ ∃ k : ℕ, ¬ Divides ξ (p^k)}

/-- The 2-adic component vanishes, including every power of 2. -/
def NullTwo (ξ : Residues) : Prop := ∀ k : ℕ, Divides ξ (2^k)

private theorem dvd_congr {a b : ℕ} (h : a ≡ b [MOD m]) : m ∣ a ↔ m ∣ b := by
  change a%m=b%m at h
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,h]

theorem Divides.restrict (h : Divides ξ n) (pm : 0<m) (pn : 0<n) (d : m ∣ n) :
    Divides ξ m :=
  (dvd_congr (ξ.compat m n pm pn d)).mp (dvd_trans d h)

private theorem enough_powers (px : 0<x)
    (H : ∀ p k : ℕ, p.Prime → p^k ∣ x → Divides ξ (p^k)) : Divides ξ x := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p k hp D
  exact (dvd_congr (ξ.compat _ _ (Nat.pow_pos hp.pos) px D)).mpr (H p k hp D)

private theorem one_prime (hp : p ∈ ξ.support) :
    Stable ξ (fun x => ∀ k : ℕ, p^k ∣ x → Divides ξ (p^k)) := by
  obtain ⟨prime,n,N⟩ := hp
  have pp : 0<p^n := Nat.pow_pos prime.pos
  refine ⟨p^n,0,pp,?_⟩
  intro x _ h k d
  have lt : k<n := by
    by_contra! le
    exact N ((dvd_congr h).mp (dvd_trans (Nat.pow_dvd_pow _ le) d))
  exact (dvd_congr (restrict h (Nat.pow_pos prime.pos) pp (Nat.pow_dvd_pow _ lt.le))).mp d

/-- Near a phase of finite support, every positive first heap divides the
phase. Each prime in the finite support costs just one modulus. -/
theorem stable_divides (hf : ξ.support.Finite) :
    Stable ξ (fun x => 0<x ∧ Divides ξ x) := by
  classical
  obtain ⟨m,N,pm,H⟩ := stable_finset hf.toFinset
    (fun p x => ∀ k : ℕ, p^k ∣ x → Divides ξ (p^k))
    (fun _ hp => one_prime (hf.mem_toFinset.mp hp))
  refine ⟨m,N+1,pm,?_⟩
  intro x hx c
  have px : 0<x := by omega
  refine ⟨px,enough_powers px ?_⟩
  intro p k hp d
  by_cases inS : p ∈ ξ.support
  · exact H x (by omega) c _ (hf.mem_toFinset.mpr inS) k d
  exact Classical.byContradiction (fun bad => inS ⟨hp,k,bad⟩)

/-- Once x divides the phase, the pair is P exactly for a further factor 2. -/
theorem pair_of_divides (px : 0<x) (h : Divides ξ x) :
    PairHit ξ x ↔ Divides ξ (2*x) := by
  have pos : 0<2*x := by omega
  have lt := ξ.small _ pos
  have d := (dvd_congr (ξ.compat x (2*x) px pos (dvd_mul_left _ _))).mpr h
  obtain ⟨k,e⟩ := d
  have klt : k<2 := Nat.lt_of_mul_lt_mul_left (a:=x) (by rw [←e,Nat.mul_comm x 2];exact lt)
  constructor
  · intro hit
    by_cases z : k=0
    · unfold Divides
      rw [e,z,mul_zero]
      exact dvd_zero _
    have r : ξ.val (2*x)=x := by rw [e,show k=1 by omega,mul_one]
    obtain ⟨L,law⟩ := exists_game
    have c : x ≡ ξ.val (2*x) [MOD 2*x] := by rw [r]
    exact (PairWindow.diag law x px ((pair_test law px px c).mpr (hit L law))).elim
  · intro H L law
    have c : 2*x ≡ ξ.val (2*x) [MOD 2*x] :=
      (dvd_refl _).modEq_zero_nat.trans (show ξ.val (2*x) ≡ 0 [MOD 2*x] from (show 2*x ∣ ξ.val (2*x) from H).modEq_zero_nat).symm
    apply (pair_test law px pos c).mp
    rw [PairWindow.swap,two_mul,PairWindow.subtract law x x px px]
    exact PairWindow.diag law x px

private theorem with_two (ev : NullTwo ξ) (px : 0<x) (h : Divides ξ x) :
    Divides ξ (2*x) := by
  apply enough_powers (by omega)
  intro p k hp d
  by_cases eq : p=2
  · subst p
    exact ev k
  have cop := ((Nat.coprime_primes hp Nat.prime_two).mpr eq).pow_left k
  exact h.restrict (Nat.pow_pos hp.pos) px (cop.dvd_of_dvd_mul_left d)

private theorem no_two {k : ℕ} (bad : ¬Divides ξ (2^k)) (px : 0<x)
    (c : x ≡ ξ.val (2^k) [MOD 2^k]) : ¬ Divides ξ (2*x) := by
  intro H
  have pp : 0<2^k := Nat.pow_pos (by decide)
  have all (j : ℕ) (le : j ≤ k) : 2^j ∣ x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have d : 2^(j+1) ∣ 2*x := by
        rw [Nat.pow_succ']
        exact Nat.mul_dvd_mul_left 2 (ih (by omega))
      have pj : 0<2^(j+1) := Nat.pow_pos (by decide)
      exact (dvd_congr (restrict c pj pp (Nat.pow_dvd_pow _ le))).mpr
        (H.restrict pj (by omega) d)
  exact bad ((dvd_congr c).mp (all k le_rfl))

/-- The pair sign stabilizes near every phase of finite support. -/
theorem stable_pair_sign (hf : ξ.support.Finite) :
    Stable ξ (fun x => PairHit ξ x ↔ NullTwo ξ) := by
  obtain ⟨m,N,pm,H⟩ := stable_divides hf
  by_cases ev : NullTwo ξ
  · refine ⟨m,N,pm,?_⟩
    intro x hx c
    obtain ⟨px,d⟩ := H x hx c
    exact iff_of_true ((pair_of_divides px d).mpr (with_two ev px d)) ev
  obtain ⟨k,bad⟩ := not_forall.mp ev
  have pp : 0<2^k := Nat.pow_pos (by decide)
  have prod := Nat.mul_pos pm pp
  refine ⟨m*2^k,N,prod,?_⟩
  intro x hx c
  obtain ⟨px,d⟩ := H x hx (restrict c pm prod (dvd_mul_right _ _))
  exact iff_of_false (fun hit => no_two bad px (restrict c pp prod (dvd_mul_left _ _))
    ((pair_of_divides px d).mp hit)) ev

private theorem near_true (ξ : Residues) : Near ξ (fun _ => True) := by
  intro m pm B
  have h : B+1 ≤ m*(B+1) := by simpa using Nat.mul_le_mul_right (B+1) (show 1≤m from pm)
  exact ⟨m*(B+1)+ξ.val m,by omega,Nat.ModEq.modulus_mul_add,trivial⟩

theorem finite_support_near_iff (hf : ξ.support.Finite) :
    Near ξ (PairHit ξ) ↔ NullTwo ξ := by
  obtain ⟨m,N,pm,H⟩ := stable_pair_sign hf
  constructor
  · intro h
    obtain ⟨x,b,c,q⟩ := h m pm N
    exact (H x b.le c).mp q
  intro ev n pn B
  have prod := Nat.mul_pos pm pn
  obtain ⟨x,l,c,_⟩ := near_true ξ (m*n) prod (N+B)
  exact ⟨x,by omega,restrict c pn prod (dvd_mul_left _ _),
    (H x (by omega) (restrict c pm prod (dvd_mul_right _ _))).mpr ev⟩

/-- Complete pair-limit classification for finite-support phases. -/
theorem finite_support_limit_iff (hf : ξ.support.Finite) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends ξ f ∧
      ∀ i j : ℕ, i < j → ∀ L : Set Pos, IsPSet L → pair (f i) (f j) ∈ L) ↔ NullTwo ξ :=
  (pair_limit_iff ξ).symm.trans (finite_support_near_iff hf)

#print axioms stable_divides
#print axioms pair_of_divides
#print axioms stable_pair_sign
#print axioms finite_support_near_iff
#print axioms finite_support_limit_iff
end BCert.Residues
