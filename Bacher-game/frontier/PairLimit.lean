import Reflect
import Mathlib.Data.Nat.Factorial.Basic

/-! Compatible residues and the exact pair criterion. Related discussions
of profinite phases are Ho2ru #2624936 and yuka30240 #2764521 on the
Left to Solve board for MathOverflow 401753. -/

namespace BCert

/-- A compatible system of ordinary residues, one for each positive modulus.
The value at modulus zero is unused. -/
structure Residues where
  val : ℕ → ℕ
  small : ∀ m, 0<m → val m < m
  compat : ∀ m n, 0<m → 0<n → m ∣ n → val n ≡ val m [MOD m]

namespace Residues
open PairWindow (pair)
variable {ξ : Residues} {m n x : ℕ} {P Q : ℕ → Prop}

/-- Realizable arbitrarily far out in every congruence neighborhood. -/
def Near (ξ : Residues) (P : ℕ → Prop) : Prop :=
  ∀ m : ℕ, 0<m → ∀ B : ℕ, ∃ x : ℕ, B<x ∧ x ≡ ξ.val m [MOD m] ∧ P x

/-- True above a fixed bound in a fixed neighborhood. -/
def Stable (ξ : Residues) (P : ℕ → Prop) : Prop :=
  ∃ m N : ℕ, 0<m ∧ ∀ x ≥ N, x ≡ ξ.val m [MOD m] → P x

def Tends (ξ : Residues) (f : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, 0<m → ∃ N : ℕ, ∀ i ≥ N, f i ≡ ξ.val m [MOD m]

theorem restrict (h : x ≡ ξ.val n [MOD n]) (pm : 0<m) (pn : 0<n) (d : m ∣ n) :
    x ≡ ξ.val m [MOD m] := (h.of_dvd d).trans (ξ.compat m n pm pn d)

theorem strict_large {f : ℕ → ℕ} (inc : StrictMono f) (pf : ∀ i, 0<f i) (i : ℕ) :
    i < f i := by
  induction i with
  | zero => exact pf 0
  | succ i ih =>
    exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (inc (Nat.lt_succ_self i))

/-- While selecting a sequence approaching the given phase one may impose
an arbitrary extra stable condition depending on the preceding bound. -/
theorem select (hit : Near ξ P) (R : ℕ → ℕ → Prop) (ok : ∀ b, Stable ξ (R b)) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i ∧ P (f i)) ∧ Tends ξ f ∧
      ∀ j, ∃ b, (∀ i < j, f i ≤ b) ∧ R b (f j) ∧
        ∀ m : ℕ, 0<m → m ≤ 2*b+1 → f j ≡ ξ.val m [MOD m] := by
  have step (b : ℕ) :
      ∃ x : ℕ, b<x ∧ P x ∧ R b x ∧ ∀ m : ℕ, 0<m → m ≤ 2*b+1 → x ≡ ξ.val m [MOD m] := by
    obtain ⟨d,N,hd,H⟩ := ok b
    let D := d * Nat.factorial (2*b+1)
    have pD : 0<D := Nat.mul_pos hd (Nat.factorial_pos _)
    obtain ⟨x,l,c,h⟩ := hit D pD (N+b)
    refine ⟨x,by omega,h,H x (by omega) (restrict c hd pD (dvd_mul_right _ _)),?_⟩
    intro m pm lt
    exact restrict c pm pD (dvd_mul_of_dvd_right (Nat.dvd_factorial pm lt) d)
  choose next H using step
  let f : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (next 0) (fun _ x => next x)
  have eq (i : ℕ) : f (i+1)=next (f i) := rfl
  have inc : StrictMono f := strictMono_nat_of_lt_succ (fun i => (H (f i)).1)
  have pf (i : ℕ) : 0<f i ∧ P (f i) := by
    cases i with
    | zero => exact ⟨(H 0).1,(H 0).2.1⟩
    | succ i => exact ⟨lt_of_le_of_lt (Nat.zero_le _) (H (f i)).1,(H (f i)).2.1⟩
  refine ⟨f,inc,pf,?_,?_⟩
  · intro m pm
    refine ⟨m+1,?_⟩
    rintro (_|i) hi
    · omega
    have := strict_large inc (fun k => (pf k).1) i
    rw [eq]
    exact (H (f i)).2.2.2 m pm (by omega)
  · rintro (_|i)
    · exact ⟨0,by simp,(H 0).2.2⟩
    exact ⟨f i,fun _ h => inc.monotone (Nat.lt_succ_iff.mp h),(H (f i)).2.2⟩

/-- A positive representative is needed because zero is not a legal heap. -/
def representative (ξ : Residues) (m : ℕ) : ℕ := ξ.val m + m

def PairHit (ξ : Residues) (x : ℕ) : Prop :=
  ∀ L : Set Pos, IsPSet L → pair x (ξ.representative (2*x)) ∈ L

theorem pair_test {L : Set Pos} (law : IsPSet L) {y : ℕ} (px : 0<x) (py : 0<y)
    (c : y ≡ ξ.val (2*x) [MOD 2*x]) :
    pair x y ∈ L ↔ pair x (ξ.representative (2*x)) ∈ L := by
  rw [PairWindow.swap x y,PairWindow.swap x (ξ.representative _)]
  apply PairWindow.pair_same law px py (by unfold representative; omega)
  exact c.trans (by simp [representative,Nat.ModEq])

/-- Exact criterion for a prescribed phase to support an infinite family
of distinct positive heaps whose every pair is P. -/
theorem pair_limit_iff (ξ : Residues) :
    Near ξ (PairHit ξ) ↔
      ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, 0<f i) ∧ Tends ξ f ∧
        ∀ i j : ℕ, i < j → ∀ L : Set Pos, IsPSet L → pair (f i) (f j) ∈ L := by
  constructor
  · intro h
    obtain ⟨f,inc,pf,lim,H⟩ := select h (fun _ _ => True)
      (fun _ => ⟨1,0,by decide,by simp⟩)
    refine ⟨f,inc,fun i => (pf i).1,lim,?_⟩
    intro i j lt L law
    obtain ⟨b,prev,_,C⟩ := H j
    have := prev i lt
    have pi := (pf i).1
    exact (pair_test law pi (pf j).1 (C _ (by omega) (by omega))).mpr ((pf i).2 L law)
  · rintro ⟨f,inc,pf,lim,H⟩ m pm B
    obtain ⟨N,F⟩ := lim m pm
    let i := N+B
    refine ⟨f i,lt_of_le_of_lt (Nat.le_add_left _ _) (strict_large inc pf i),
      F i (Nat.le_add_right _ _),?_⟩
    intro L law
    have pi := pf i
    obtain ⟨M,C⟩ := lim (2*f i) (by omega)
    let j := i+M+1
    have l : i < j := by dsimp [j]; omega
    exact (pair_test law pi (pf j) (C j (by dsimp [j];omega))).mp (H i j l L law)

#print axioms select
#print axioms pair_limit_iff
end Residues
end BCert
