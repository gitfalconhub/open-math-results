import PatternCount
import Windows

/-!
A bounded potential on a finite-state counter. The averaging is over
all finite binary test patterns. The game words need not be random.
-/
namespace BCert.Sweep
open Finset
open scoped Classical

structure Rule (α σ : Type) where
  turn : σ → α → σ × ℕ
  bias : σ → ℕ

namespace Rule
variable {α σ : Type} {m D R H : ℕ} (T : Rule α σ)

def bill (s : σ) : {m : ℕ} → (Fin m → α) → ℕ
  | 0, _ => 0
  | _+1, w => (T.turn s (w 0)).2 + bill (T.turn s (w 0)).1 (Fin.tail w)

theorem prepend (s : σ) (a : α) (w : Fin m → α) :
    T.bill s (Fin.cons (α:=fun _ : Fin (m+1) => α) a w) =
      (T.turn s a).2 + T.bill (T.turn s a).1 w := by
  rw [bill,Fin.cons_zero,Fin.tail_cons]

variable [Fintype α]

structure Balance (D R H : ℕ) : Prop where
  bound (s : σ) : T.bias s ≤ H
  equation (s : σ) : (∑ a : α, (D*(T.turn s a).2 + T.bias (T.turn s a).1)) =
    Fintype.card α * (R + T.bias s)

theorem splitHead (f : (Fin (m+1) → α) → ℕ) :
    (∑ w, f w) = ∑ a : α, ∑ w : Fin m → α,
      f (Fin.cons (α:=fun _ : Fin (m+1) => α) a w) := by
  let e := Fin.consEquiv (fun _ : Fin (m+1) => α)
  rw [← Fintype.sum_equiv e (fun u => f (e u)) f (fun _ => rfl),
    Fintype.sum_prod_type]
  rfl

theorem mean (bal : T.Balance D R H) (m : ℕ) (s : σ) :
    Fintype.card α ^ m * (R*m + T.bias s) ≤
      ∑ w : Fin m → α, (D*T.bill s w + H) := by
  induction m generalizing s with
  | zero =>
    simpa [bill] using bal.bound s
  | succ m ih =>
    rw [splitHead]
    let K := Fintype.card α ^ m
    calc
      _ = K * (Fintype.card α * (R*m) + Fintype.card α * (R + T.bias s)) := by
        unfold K;ring
      _ = ∑ a : α, (K*(R*m + T.bias (T.turn s a).1) + K*(D*(T.turn s a).2)) := by
        rw [← bal.equation s,← show (∑ _ : α, R*m) = Fintype.card α * (R*m) by simp,
          ← sum_add_distrib,mul_sum]
        apply sum_congr rfl
        intro a _
        ring
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        apply (Nat.add_le_add_right (ih (T.turn s a).1) _).trans
        rw [← show (∑ _ : Fin m → α, D*(T.turn s a).2) = K*(D*(T.turn s a).2)
          by simp [K],← sum_add_distrib]
        apply sum_le_sum
        intro w _
        rw [prepend]
        exact le_of_eq (by ring)

#print axioms mean
end Rule
end BCert.Sweep
