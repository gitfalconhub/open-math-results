import CopyRough
import CopyWindow

/- One copy at scale d is held fixed. The other proposed copy has scale v.
   Each of its heaps is tested separately against the entire fixed copy.
   This is a necessary test, and is weaker than joint compatibility. -/
namespace BCert.Copies
open Residues _root_.BCert.Uniform
variable {s : List ℕ} {p d v B H a P k r : ℕ} {S : Set ℕ}

def Individual (s : List ℕ) (d v : ℕ) : Prop :=
  v.Coprime d ∧ ∀ t ∈ s, Test s d (v*t)

theorem individual_of_copies (ok : CompatibleScales (members s) p d) :
    Frequent p (Individual s d) := by
  obtain ⟨T,g,_,fix,M⟩ := ok
  intro n m
  obtain ⟨v,lt,hit,cop,dv⟩ := M n m
  refine ⟨v,lt,dv,cop.symm,?_⟩
  intro t ht L law U ne sub
  apply g L law U ne
  intro z hz
  rcases List.mem_cons.mp (sub hz) with e|h
  · rw [e]; exact hit.2 t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact fix.2 u hu

theorem individual_period (pos : ∀ t ∈ s, 0 < t) (dv : d ∣ P)
    (step : ∀ x ≥ a, Test s d (x+P) ↔ Test s d x) :
    ∀ x ≥ a, Individual s d (x+P) ↔ Individual s d x := by
  intro x hx
  have cg : x+P ≡ x [MOD d] := by
    simpa using (dv.modEq_zero_nat.add_left x)
  unfold Individual
  refine and_congr ?_ (forall_congr' fun t => forall_congr' fun h => ?_)
  · unfold Nat.Coprime
    rw [cg.gcd_eq]
  have l : x ≤ x*t := by simpa using Nat.mul_le_mul_left x (pos t h)
  rw [Nat.add_mul]
  exact repeatPeriod step _ (hx.trans l) t

/-- Works with any proved period divisible by d, including a shorter period
    tailored to the particular seed and scale. -/
theorem individual_window (pos : ∀ t ∈ s, 0 < t) (dv : d ∣ P)
    (period : 0 < P) (step : ∀ x ≥ a, Test s d (x+P) ↔ Test s d x)
    (prime : p.Prime) :
    ∃ e R : ℕ, P=p^e*R ∧ p.Coprime R ∧
      (Frequent p (Individual s d) ↔
        ∃ y ≥ a, y < a+P ∧ p^e ∣ y ∧ Individual s d y) :=
  prime_window prime period (individual_period pos dv step)

/-- An unconditional finite test for each given scale. -/
theorem one_period (width : Narrow B s) (height : (↑s : Pos).sum ≤ H)
    (nd : s.Nodup) (hd : 0 < d) (prime : p.Prime) :
    ∃ e R : ℕ, d*cycle B H=p^e*R ∧ p.Coprime R ∧
      (Frequent p (Individual s d) ↔
        ∃ y ≥ d*start B H, y < d*start B H + d*cycle B H ∧
          p^e ∣ y ∧ Individual s d y) :=
  individual_window (fun t ht => (width t ht).1) (dvd_mul_right _ _)
    (Nat.mul_pos hd (pos_cycle B H))
    (fun _ hx => uniform_dilation width height nd hd hx) prime

def Passes (s : List ℕ) (B H p d : ℕ) : Prop :=
  ∃ e R : ℕ, d*cycle B H=p^e*R ∧ p.Coprime R ∧
    ∃ y ≥ d*start B H, y < d*start B H + d*cycle B H ∧
      p^e ∣ y ∧ Individual s d y

/-- Infinite occurrence forces the same prime in every one of a succession
    of finite tests at scales with no small prime factors. -/
theorem necessary (width : Narrow B s) (height : (↑s : Pos).sum ≤ H)
    (nd : s.Nodup) (trapped : Stops (members s))
    (pr : 0 < r) (even : r%2=0) (small : r ∣ 12)
    (a : k ∈ s) (b : k*r ∈ s) (good : Good S) (inf : (Occurs (members s) S).Infinite) :
    ∃ p, Options r p ∧ ∀ N : ℕ, ∃ d > N, Rough N d ∧ Passes s B H p d := by
  obtain ⟨p,P,Q⟩ := rough_scales trapped good inf (width k a).1 pr even small a b
  have prime : p.Prime := by rcases P with rfl|⟨rfl,_⟩ <;> decide
  refine ⟨p,P,?_⟩
  intro N
  obtain ⟨d,lt,h,D⟩ := Q N
  obtain ⟨e,R,f,c,W⟩ := one_period width height nd (by omega : 0 < d) prime
  exact ⟨d,lt,h,e,R,f,c,W.mp (individual_of_copies D)⟩

#print axioms individual_of_copies
#print axioms individual_period
#print axioms individual_window
#print axioms one_period
#print axioms necessary
end BCert.Copies
