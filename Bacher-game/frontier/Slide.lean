import Mathlib

/-!
Descending one level of finite differences. An interval with sufficiently
small downward steps and sufficiently large total drop contains a long
piece with values just above the same even integer.
-/
namespace BCert.Chain.Poly

def Slide (T : ℕ) (G : ℕ → ℚ) (a b : ℕ) : Prop :=
  a ≤ b ∧ (T : ℚ) ≤ G a - G b ∧
  ∀ i, a ≤ i → i < b → 0 ≤ G i - G (i+1) ∧ G i - G (i+1) ≤ 1/(T : ℚ)

theorem walk {a b : ℕ} {G : ℕ → ℚ} {u v : ℚ} (ab : a ≤ b)
    (steps : ∀ i, a ≤ i → i < b → u ≤ G i - G (i+1) ∧ G i - G (i+1) ≤ v) :
    ((b : ℚ)-a)*u ≤ G a - G b ∧ G a - G b ≤ ((b : ℚ)-a)*v := by
  induction b, ab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    obtain ⟨lo,hi⟩ := ih (fun i l r => steps i l (by omega))
    obtain ⟨st,en⟩ := steps b h (by omega)
    rw [Nat.cast_succ]
    constructor <;> linarith only [lo,hi,st,en]

theorem crossing {T a b : ℕ} {G : ℕ → ℚ} (slide : Slide T G a b)
    (size : 4 ≤ T) {w : ℚ} (lo : 0 < w) (hi : w ≤ 1) :
    ∃ z : ℤ, ∃ p : ℕ, a < p ∧ p ≤ b ∧ G b ≤ 2*(z : ℚ) ∧
      G p ≤ 2*(z : ℚ)+w ∧ 2*(z : ℚ)+w < G (p-1) := by
  obtain ⟨ab,total,_⟩ := slide
  let z := ⌈G b/2⌉
  have endPt : G b ≤ 2*(z : ℚ) := by
    unfold z
    linarith only [Int.le_ceil (G b/2)]
  have startPt : 2*(z : ℚ)+w < G a := by
    have big : (4:ℚ) ≤ T := by exact_mod_cast size
    unfold z
    linarith only [Int.ceil_lt_add_one (G b/2),hi,total,big]
  have hits : ∃ p : ℕ, a ≤ p ∧ G p ≤ 2*(z : ℚ)+w :=
    ⟨b,ab,by linarith only [endPt,lo]⟩
  let p := Nat.find hits
  have spec : a ≤ p ∧ G p ≤ 2*(z : ℚ)+w := Nat.find_spec hits
  have gt : a < p := by
    rcases spec.1.eq_or_lt with h|h
    · exact (not_lt_of_ge spec.2 (h ▸ startPt)).elim
    exact h
  refine ⟨z,p,gt,Nat.find_min' hits ⟨ab,by linarith only [endPt,lo]⟩,endPt,spec.2,?_⟩
  by_contra! fail
  exact Nat.find_min hits (show p-1 < p by omega) ⟨by omega,fail⟩

def nextSize (t : ℕ) := 8*t*t*t

theorem size_inc {t : ℕ} (big : 4 ≤ t) : 4 ≤ nextSize t := by
  unfold nextSize
  have s := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl 8) big) big) big
  omega

theorem segment {t a b : ℕ} {G : ℕ → ℚ} (big : 4 ≤ t)
    (slide : Slide (nextSize t) G a b) :
    ∃ z : ℤ, ∃ p : ℕ, a ≤ p ∧ p+2*t*t ≤ b ∧
      ∀ i, p ≤ i → i < p+2*t*t →
        1/(2*(t : ℚ)) ≤ G i - 2*z ∧ G i - 2*z ≤ 1/(t : ℚ) := by
  have qt : (4:ℚ) ≤ t := by exact_mod_cast big
  have pt : (0:ℚ) < t := by linarith
  have up : 1/(t : ℚ) ≤ 1 := by
    apply (div_le_iff₀ pt).mpr
    linarith
  obtain ⟨z,p,ap,pb,tail,top,passed⟩ := crossing slide (size_inc big)
    (by positivity : (0:ℚ)<1/t) up
  have past {i : ℕ} (pi : p ≤ i) (ib : i ≤ b) (short : i < p+2*t*t) :
      1/(2*(t : ℚ)) ≤ G i - 2*z := by
    have steps := (walk (G:=G) (u:=0) (v:=1/(nextSize t : ℚ))
      (by omega : p-1 ≤ i) (fun j l r => slide.2.2 j (by omega) (by omega))).2
    have dist : (i : ℚ) - ((p-1 : ℕ) : ℚ) ≤ 2*t*t := by
      apply sub_le_iff_le_add.mpr
      exact_mod_cast (by omega : i ≤ 2*t*t+(p-1))
    have cost : ((i : ℚ) - ((p-1 : ℕ) : ℚ))*(1/(nextSize t : ℚ)) ≤ 1/(2*t) := by
      unfold nextSize
      push_cast
      field_simp
      linarith only [dist,show 0 ≤ (t : ℚ)^2 by positivity]
    have double : (1:ℚ)/t = 2*(1/(2*t)) := by field_simp
    linarith only [double,cost,steps,passed]
  have last : p+2*t*t ≤ b := by
    by_contra! early
    have ok := past pb le_rfl early
    linarith only [tail,ok,show (0:ℚ)<1/(2*t) by positivity]
  refine ⟨z,p,ap.le,last,?_⟩
  intro i pi short
  have mono := (walk (G:=G) (u:=0) (v:=1/(nextSize t : ℚ)) pi
    (fun j l r => slide.2.2 j (by omega) (by omega))).1
  exact ⟨past pi (by omega) short,by linarith only [mono,top]⟩

#print axioms segment
end BCert.Chain.Poly
