import Row12Defs
import Mathlib.Tactic.Ring

/- Sharpening the periodic threshold in the four-pile law of Ho2ru
   (Left to Solve, 2625764). We use paired even/odd rows. -/
namespace BCert.Row12
variable {L : Set Pos} {i j m : ℕ}

structure Rules (L : Set Pos) : Prop where
  left : ∀ {i j : ℕ}, 2≤i → 2*i<j →
    (E L i j ↔ ¬E L (i-1) j ∧ ¬E L i (j-1) ∧ ¬E L i (j-i) ∧ ¬H L i (j-1))
  right : ∀ {i j : ℕ}, 2≤i → 2*i<j →
    (D L i j ↔ ¬D L (i-1) j ∧ ¬D L i (j-1) ∧ ¬H L i j)
  middle : ∀ {i j : ℕ}, 2≤i → 2*i<j →
    (H L i j ↔ (j/i)%2=1 ∧ ¬D L (i-1) j ∧ ¬H L (i-1) j ∧ ¬H L i (j-1) ∧ ¬E L i j)

theorem high (hi : 2≤i) : 2*i < T (i-1) := by
  obtain ⟨u,rfl⟩ : ∃ u, i=u+2 := ⟨i-2,by omega⟩
  unfold T
  rw [show u+2-1=u+1 by omega]
  by_cases u0 : u=0
  · subst u;decide
  have sq : 0<u^2 := Nat.pow_pos (by omega)
  split <;> ring_nf <;> omega

theorem spacing (hi : 2≤i) :
    T i = T (i-1) + (if i%2=1 then 4*i+1 else 1) := by
  obtain ⟨u,rfl⟩ : ∃ u, i=u+2 := ⟨i-2,by omega⟩
  unfold T
  rw [show u+2-1=u+1 by omega]
  split_ifs <;> first | omega | ring

theorem even_step (R : Rules L) (hi : 2≤i) (ev : i%2=0)
    (big : 2*i<m) (prev : ∀ t≥m, Phase L (i-1) t) (hj : m+1≤j) :
    Phase L i j := by
  have pre (t : ℕ) (ht : m≤t) :
      (E L (i-1) t ↔ t%2=1) ∧ (D L (i-1) t ↔ t%2=1) ∧ ¬H L (i-1) t := by
    have h := prev t ht
    rwa [Phase,if_pos (by omega)] at h
  have off (t : ℕ) (ht : m≤t) (odd : t%2=1) : ¬E L i t ∧ ¬D L i t ∧ ¬H L i t := by
    obtain ⟨a,b,_⟩ := pre t ht
    exact ⟨fun e => ((R.left hi (by omega : 2*i<t)).mp e).1 (a.mpr odd),
      fun d => ((R.right hi (by omega : 2*i<t)).mp d).1 (b.mpr odd),
      fun h => ((R.middle hi (by omega : 2*i<t)).mp h).2.1 (b.mpr odd)⟩
  rw [Phase,if_neg (by omega)]
  by_cases odd : j%2=1
  · rw [if_pos odd];exact off j (by omega) odd
  rw [if_neg odd]
  obtain ⟨a,b,c⟩ := pre j (by omega)
  obtain ⟨e,d,h⟩ := off (j-1) (by omega) (by omega)
  have E₀ : ¬E L (i-1) j := fun q => odd (a.mp q)
  have D₀ : ¬D L (i-1) j := fun q => odd (b.mp q)
  have k : 2*i<j := by omega
  refine ⟨?_,?_,?_⟩
  · rw [R.left hi k]
    simp only [E₀,e,h,not_false_eq_true,true_and,and_true]
  · rw [R.middle hi k]
    simp only [D₀,c,h,not_false_eq_true,true_and]
  · rw [R.right hi k]
    simp only [D₀,d,not_false_eq_true,true_and]

/-- Subtracting one from an odd number with even quotient cannot
    change that quotient. One subsequent divisor therefore flips it. -/
theorem flip {u : ℕ} (hi : 0<i) (odd : u%2=1) (large : i<u) (even : (u/i)%2=0) :
    ((u-1-i)/i)%2=1 := by
  have low := Nat.div_mul_le_self u i
  have neq : u/i*i ≠ u := by
    intro eq
    have h := congrArg (·%2) eq
    rw [Nat.mul_mod,even,zero_mul,odd] at h
    contradiction
  have hi' := Nat.lt_mul_div_succ u hi
  rw [Nat.mul_comm] at hi'
  have E : (u-1)/i=u/i := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.div_eq_sub_div hi (by omega : i≤u-1)] at E
  omega

end BCert.Row12
