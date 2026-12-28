import ChainLong
import ChainUpper

/-!
Keep the analytic theorem separate from the optional finite interval check.
The linear and large-scale statements use only the analytic proof.
-/
namespace BCert.Chain
open Magnify
variable {L : Set Pos} {x b t s c : ℕ}

/-- The small parameter region left between the two symbolic arguments. -/
def ShortFit : Prop :=
  ∀ {a k s : ℕ}, 0<a →
    ((k=3 ∧ s%2=1 ∧ 7 ≤ s) ∨ (k=4 ∧ s%8=0 ∧ 8 ≤ s)) →
    2*a+2 < s → s < margin k+k → 6*s≤a*a → Fitted a k (s-k)

/-- Additional supplies of replies beyond the quadratic range can be
    passed to the game induction without changing that induction. -/
def Supply (x b : ℕ) : Prop :=
  ∀ {L : Set Pos} {a k s : ℕ}, IsPSet L → x=2*a → (k=3 ∨ k=4) →
    (s-k)%2=0 → s≤b → a*a < 6*s → ¬Q L (2*a) (k*(2*a)) (s*(2*a)-1)

theorem Supply.lower (supply : Supply x b) (le : t≤b) : Supply x t := by
  intro L a k s law eq side ev bound big
  exact supply law eq side ev (by omega) big

/-- The optional ShortFit premise is used only in the finite supplement. -/
def Within (x b : ℕ) : Prop :=
  b≤x+2 ∨ (24*b≤x*x ∧ (5200≤x ∨ ShortFit)) ∨ (5200≤x ∧ Supply x b)

theorem Within.lower (cap : Within x b) (le : t≤b) : Within x t := by
  rcases cap with small|⟨slow,rest⟩|⟨big,supply⟩
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl ⟨by omega,rest⟩)
  · exact Or.inr (Or.inr ⟨big,Supply.lower supply le⟩)

theorem Within.positive (cap : Within x b) (lo : 7≤b) : 0<x := by
  by_contra bad
  have zero : x=0 := by omega
  rw [zero] at cap
  unfold Within at cap
  omega

theorem Within.analytic (range : b≤x+2 ∨ (5200≤x ∧ 24*b≤x*x)) :
    Within x b := by
  rcases range with small|⟨big,slow⟩
  · exact Or.inl small
  · exact Or.inr (Or.inl ⟨slow,Or.inl big⟩)

private theorem translated (law : IsPSet L) {k : ℕ} (hx : x%2=0)
    (kind : (k=3 ∧ s%2=1 ∧ 7 ≤ s) ∨ (k=4 ∧ s%8=0 ∧ 8 ≤ s))
    (cap : Within x s) (above : x+2 < s) :
    ¬Q L x (k*x) (s*x-1) := by
  unfold Within at cap
  have rest : (24*s≤x*x ∧ (5200≤x ∨ ShortFit)) ∨ (5200≤x ∧ Supply x s) :=
    cap.resolve_left (by omega)
  let a:=x/2
  have scale : x=2*a := by unfold a;omega
  have square : x*x=4*(a*a) := by rw [scale];ring
  by_cases hi : a*a < 6*s
  · obtain ⟨_,supply⟩ := rest.resolve_left (by omega)
    rw [scale]
    exact supply law scale (by omega) (by omega) le_rfl hi
  have opt : 5200≤x ∨ ShortFit := by
    rcases rest with h|h
    · exact h.2
    · exact Or.inl h.1
  have cut : 6*s≤a*a := by omega
  have pm : 0<a := by
    by_contra bad
    rw [show a=0 by omega] at cut
    omega
  have size : 1323 ≤ margin k ∧ margin k≤5184 := by
    rcases kind with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> decide
  have res : ¬Q L (2*a) (k*(2*a)) ((s-k+k)*(2*a)-1) := by
    by_cases short : s < margin k+k
    · have checked : ShortFit := opt.resolve_left (by omega)
      exact highOfFit law pm (by omega) (by omega) (by omega)
        (checked pm kind (by omega) short cut)
    have width : 90≤a := by
      by_contra low
      have sq : a*a≤89*89 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have enough : 2*k*(2*k+1)≤a := by
      rcases kind with ⟨rfl,_,_⟩|⟨rfl,_,_⟩ <;> omega
    exact highRule law (by omega) (by omega) (by omega) enough (by omega) (by omega)
  rw [show s-k+k=s by omega,←scale] at res
  exact res

theorem blockThree (law : IsPSet L) (hx : x%2=0) (hs : s%2=1)
    (lo : 7 ≤ s) (cap : Within x s) :
    ¬Q L x (3*x) (s*x-1) := by
  by_cases above : x+2 < s
  · exact translated law hx (Or.inl ⟨rfl,hs,lo⟩) cap above
  exact noHighThree law hx hs lo (by omega)

theorem blockFour (law : IsPSet L) (hx : x%2=0) (pc : 0<c)
    (cap : Within x (8*c)) :
    ¬Q L x (4*x) (8*c*x-1) := by
  by_cases above : x+2<8*c
  · exact translated law hx (Or.inr ⟨rfl,by omega,by omega⟩) cap above
  exact noHighFour law hx pc (by omega)

#print axioms blockThree
#print axioms blockFour
end BCert.Chain
