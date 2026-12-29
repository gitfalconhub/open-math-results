import GapGame
import ThirdGame

/-! Exact signed variation, and a certificate using no final
interior entries. The losses in the second scheme include every
old rise with a northern one at the destination. -/
namespace BCert.Row12.Crossing
open Travel BCert.Row12.Warm Early BCert.Window BCert.Second BCert.Second.Gap
open scoped Classical
variable {L : Set Pos} {k j a n r : ℕ}

open Progression
variable {t b : ℕ}

theorem balance_game (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (stop : t+b ≤ horizon k) (ha : 1 ≤ a) (fit : a+n<k)
    (f : ℕ → Bool) :
    let q := account L k f
    let v := Travel.sample L k
    ups (v (t+b)) a n + q.side t b (a+n) + Flow.rect q.minus t b a n +
      Flow.rect q.waste t b a n =
    ups (v t) a n + Flow.rect q.plus t b a n + q.side t b a := by
  apply ledger
  intro j r lo hi low high
  exact step law hk (by omega) (by omega) (by omega) (by omega) f

noncomputable def input (L : Set Pos) (k t b a n : ℕ) (f : ℕ → Bool) :=
  let q := account L k f
  ups (Travel.sample L k t) a n + Flow.rect q.plus t b a n + q.side t b a

noncomputable def credit (L : Set Pos) (k t b a n : ℕ) (f : ℕ → Bool) :=
  let q := account L k f
  q.side t b (a+n) + Flow.rect q.minus t b a n

theorem exact_count (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (stop : t+b ≤ horizon k) (ha : 1 ≤ a) (fit : a+n<k)
    (f : ℕ → Bool) :
    let q := account L k f
    let w := Travel.sample L k (t+b)
    changes w a n + unit (w (a+n)) + 2*credit L k t b a n f +
        2*Flow.rect q.waste t b a n =
      2*input L k t b a n f + unit (w a) := by
  have e := balance_game law hk ht stop ha fit f
  have v := Gap.variation (Travel.sample L k (t+b)) a n
  dsimp only [credit,input] at *
  omega

theorem bound (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t)
    (stop : t+b = horizon k) (ha : 1 ≤ a) (fit : a+n<k)
    (f : ℕ → Bool) :
    Ends.edges (Ends.atHeap L k) a (a+n) + 2*credit L k t b a n f ≤
      2*input L k t b a n f + 1 := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n + _ ≤ _
  rw [←stop]
  have h := exact_count law hk ht stop.le ha fit f
  have bit : unit (Travel.sample L k (t+b) a) ≤ 1 := by unfold unit;split <;> omega
  dsimp only at h
  omega

theorem family_of_directed (law : IsPSet L) (c D M : ℕ)
    (low : ∀ p, c < p → p.Prime → p%2=1 → ∀ m, 0 < m →
      ∃ u, 0 < u ∧ let k := p^(m*u+1);
        5 ≤ k ∧ ∃ a n t b f, 1 ≤ a ∧ a+n<k ∧ k ≤ n^D ∧ 1 ≤ t ∧
          t+b=horizon k ∧ (3*M+1)*(2*input L k t b a n f + 1) <
            M*n + (3*M+1)*(2*credit L k t b a n f)) :
    Family := by
  by_contra none
  obtain ⟨p,g,hp,o,m,hm,bs⟩ := Powers.nearThird law none D M c
  obtain ⟨u,hu,hk,a,n,t,b,f,ha,fit,wide,ht,endpt,win⟩ := low p g hp o m hm
  have x := bs u hu a n ha fit wide
  have y := Nat.mul_le_mul_left (3*M+1) (bound law hk ht endpt ha fit f)
  rw [Nat.mul_add] at y
  omega

#print axioms balance_game
#print axioms exact_count
#print axioms bound
#print axioms family_of_directed

end BCert.Row12.Crossing
