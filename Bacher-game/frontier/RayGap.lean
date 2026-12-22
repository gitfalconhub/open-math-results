import Rows
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/- Discrepancy propagation for the two-delay recurrence in Bacher's game. -/
namespace BCert.EvenRay

variable {a b T x y c : ℕ} {V W : ℕ → Prop}

def Clock (a T : ℕ) (V : ℕ → Prop) : Prop :=
  ∀ n ≥ T, V (n+2*a) ↔ V n

def Law (a b T : ℕ) (V W : ℕ → Prop) : Prop :=
  ∀ n ≥ T, V n ↔ (¬W n ∧ ¬V (n-b)) ∧ ¬V (n-a)

def Bad (a : ℕ) (V : ℕ → Prop) (n : ℕ) : Prop :=
  ¬(V (n+2*a) ↔ V n)

def Forced (a c T : ℕ) (V : ℕ → Prop) : Prop :=
  ∀ n ≥ T, n ≡ c [MOD 2*a] → (V n ↔ ¬V (n-a))

theorem Clock.congr (h : Clock a T V) (hx : T ≤ x) (hy : T ≤ y)
    (eq : x ≡ y [MOD 2*a]) : V x ↔ V y := by
  have right (m n : ℕ) (hm : T ≤ m) (le : m ≤ n) (e : m ≡ n [MOD 2*a]) : V n ↔ V m := by
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' le).mp e
    have H := repeatPeriod (P:=V) h m hm k
    rwa [←hk,Nat.add_sub_of_le le] at H
  rcases le_total x y with le|le
  · exact (right _ _ hx le eq).symm
  · exact right _ _ hy le eq.symm

theorem Law.excludes (h : Law a b T V W) (hx : T ≤ x) (v : V x) : ¬V (x+a) := by
  intro yes
  have no := ((h _ (by omega)).mp yes).2
  exact no (by simpa using v)

/-- A discrepancy must have an earlier one, one column back. -/
theorem Law.back (h : Law a b T V W) (clock : Clock a T W) (hb : b ≤ T)
    (hx : T+a ≤ x) (bad : Bad a V x) :
    Bad a V (x-b) ∨ Bad a V (x-a-b) := by
  classical
  by_contra neither
  have e₀ : V (x+2*a-b) ↔ V (x-b) := by
    rw [show x+2*a-b = x-b+2*a by omega]
    exact Classical.byContradiction fun z => neither (Or.inl z)
  have e₁ : V (x+a-b) ↔ V (x-a-b) := by
    rw [show x+a-b = x-a-b+2*a by omega]
    exact Classical.byContradiction fun z => neither (Or.inr z)
  let U := fun t => ¬W t ∧ ¬V (t-b)
  have u₀ : U (x+2*a) ↔ U x := and_congr (not_congr (clock x (by omega))) (not_congr e₀)
  have w : W (x+a) ↔ W (x-a) := by
    have g := clock (x-a) (by omega)
    rwa [show x-a+2*a=x+a by omega] at g
  have u₁ : U (x+a) ↔ U (x-a) := and_congr (not_congr w) (not_congr e₁)
  have f (n : ℕ) (hn : T ≤ n) : V n ↔ U n ∧ ¬V (n-a) := h n hn
  apply bad
  rw [f (x+2*a) (by omega),u₀,show x+2*a-a=x+a by omega]
  by_cases g : U (x-a)
  · rw [f (x+a) (by omega),Nat.add_sub_cancel, and_iff_right (u₁.mpr g),not_not]
    exact and_iff_right_of_imp fun v => ((f _ (by omega)).mp v).1
  · have old : ¬V (x-a) := fun v => g ((f _ (by omega)).mp v).1
    have new : ¬V (x+a) := fun v => g (u₁.mp ((f _ (by omega)).mp v).1)
    rw [f x (by omega), and_iff_left old, and_iff_left new]

/-- Iterate the backward step, retaining both length bounds and the column. -/
theorem Law.walk (h : Law a b T V W) (clock : Clock a T W) (hb : b ≤ T)
    (k : ℕ) (hx : T+a+(a+b)*k ≤ x) (bad : Bad a V x) :
    ∃ y, Bad a V y ∧ x ≤ y+(a+b)*k ∧ y+b*k ≤ x ∧ y+b*k ≡ x [MOD a] := by
  induction k with
  | zero => exact ⟨x,bad,by simp,by simp,by simp; exact Nat.ModEq.rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ] at *
    obtain ⟨y,by',lo,hi,eq⟩ := ih (by omega)
    rcases h.back clock hb (by omega : T+a≤y) by' with v|v
    · exact ⟨y-b,v,by omega,by omega,by rw [show y-b+(b*k+b)=y+b*k by omega]; exact eq⟩
    · refine ⟨y-a-b,v,by omega,by omega,?_⟩
      have e : y-a-b+(b*k+b)+a = y+b*k := by omega
      change (y-a-b+(b*k+b))%a=x%a
      rw [← Nat.add_mod_right (y-a-b+(b*k+b)) a,e]
      exact eq

private theorem next_forced (h : Law a b T V W) (forced : Forced a c T V)
    (hx : T≤x) (eq : x ≡ c [MOD 2*a]) (yes : V x) : V (x+2*a) := by
  have e : x+2*a ≡ c [MOD 2*a] := by
    change (x+2*a)%(2*a)=c%(2*a)
    rw [Nat.add_mod_right]
    exact eq
  apply (forced _ (by omega) e).mpr
  rw [show x+2*a-a=x+a by omega]
  exact h.excludes hx yes

/-- On a forced residue there is at most one discrepancy. -/
theorem Law.once (h : Law a b T V W) (forced : Forced a c T V)
    (hx : T≤x) (lt : x<y) (ex : x ≡ c [MOD 2*a]) (ey : y ≡ c [MOD 2*a])
    (bx : Bad a V x) (by' : Bad a V y) : False := by
  classical
  have first : V (x+2*a) := by
    by_cases v : V x
    · exact next_forced h forced hx ex v
    · exact Classical.byContradiction fun no => bx (iff_of_false no v)
  have yes (k : ℕ) : V (x+2*a*(k+1)) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      rw [Nat.mul_succ (2*a) (k+1),← Nat.add_assoc]
      exact next_forced h forced (by omega)
        (Nat.add_modulus_mul_modEq_iff.mpr ex) ih
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' lt.le).mp (ex.trans ey.symm)
  cases k with
  | zero => rw [Nat.mul_zero] at hk; omega
  | succ k =>
    have e : x+2*a*(k+1)=y := by rw [←hk, Nat.add_sub_of_le lt.le]
    have v : V y := e ▸ yes k
    exact by' (iff_of_true (next_forced h forced (by omega) ey v) v)

end BCert.EvenRay
