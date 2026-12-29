import BeltRates

namespace BCert.Late
open Window Row12 Row12.Powers Row12.Progression Row12.UnitRows
variable {L : Set Pos} {k X D : ℕ}

/-- Rates on a single power. The accuracy parameter is X. -/
def earlyRates (L : Set Pos) (k D X : ℕ) :=
  (2*X*(k-2) < (9*X+1)*changes (Travel.sample L k (k/3-1)) 1 (k-2)) ∧
  ∀ a n : ℕ, k/3+2 ≤ a → a+n < k → k ≤ n^D →
    X*n < (3*X+1)*changes (Travel.sample L k (k/3-1)) a n

theorem rates (law : IsPSet L) (big : 300*(X+1)+(40*(X+1))^D < k)
    (res : k%3=1) (pos : 0<X) (wide : 2≤D) (h : Third L k D (6*X)) :
    earlyRates L k D X := by
  constructor
  · apply whole law pos (by omega) res
    intro a n lo fit size
    have n1 : 1 ≤ n := by
      by_contra bad
      rw [show n=0 by omega] at size
      simp at size
      omega
    exact h a n lo fit (size.trans (Nat.pow_le_pow_right n1 wide))
  intro a n lo fit length
  have long : 40*(X+1) ≤ n := by
    by_contra bad
    have v := Nat.pow_le_pow_left (le_of_not_ge bad) D
    omega
  have better : Third L k D (2*X) := by
    intro y z hy hz high
    have b := h y z hy hz high
    ring_nf at b ⊢
    omega
  exact localRate law (by omega) res pos better lo fit long length

/-- The exponent step can be fixed before choosing the rate. -/
theorem frequent (law : IsPSet L) (none : ¬ Family) (wide : 2≤D) :
    ∃ m : ℕ, 0 < m ∧ ∀ X : ℕ, 0<X → ∀ c : ℕ, ∃ p : ℕ,
      c < p ∧ p.Prime ∧ p%6=1 ∧ ∀ t : ℕ, 0<t → earlyRates L (p^(m*t+1)) D X := by
  let start : Course := ⟨3,1,0,by decide,by decide,by decide⟩
  obtain ⟨s,sub,rows⟩ := perClass law none start
  obtain ⟨m,hm,many⟩ := rows D
  refine ⟨m,hm,fun X pos c => ?_⟩
  obtain ⟨b,allp⟩ := many (6*X)
  obtain ⟨p,gt,hp,mem⟩ := s.primes (b+c+300*(X+1)+(40*(X+1))^D)
  have here := Course.inheritIndex sub mem
  have md : p ≡ 1 [MOD 3] := here.2.2
  have rem : p%3=1 := md
  refine ⟨p,by omega,hp,by have := mem.2.1;omega,fun t ht => ?_⟩
  have min := Nat.le_self_pow (by omega : m*t+1 ≠ 0) p
  have stay := md.pow (m*t+1)
  rw [one_pow] at stay
  have gt1 : 300*(X+1)+(40*(X+1))^D < p :=
    lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_left _ _) _) gt
  have gt2 : b < p := by omega
  have rem2 : p^(m*t+1)%3 = 1 := stay
  exact rates law (lt_of_lt_of_le gt1 min) rem2 pos wide (allp p gt2 hp mem t ht)

theorem from_fifth (law : IsPSet L) (c : ℕ)
    (cap : ∀ p, c < p → p.Prime → p%6=1 → ∀ m, 0 < m →
      ∃ t, 0<t ∧ let k := p^(m*t+1);
        5*changes (Travel.sample L k (k/3-1)) 1 (k-2) ≤ k-2) : Family := by
  by_contra none
  obtain ⟨m,hm,rate⟩ := frequent law none (D:=2) le_rfl
  obtain ⟨p,gt,hp,mod,test⟩ := rate 1 (by decide) c
  obtain ⟨t,ht,small⟩ := cap p gt hp mod m hm
  have x := (test t ht).1
  dsimp only at small
  omega

theorem from_interval (law : IsPSet L) (c : ℕ) (wide : 2≤D)
    (cap : ∀ m, 0 < m → ∃ X, 0<X ∧
      ∀ p, c < p → p.Prime → p%6=1 →
      ∃ t, 0<t ∧ let k := p^(m*t+1);
        ∃ a n, k/3+2 ≤ a ∧ a+n < k ∧ k ≤ n^D ∧
         (3*X+1)*changes (Travel.sample L k (k/3-1)) a n ≤ X*n) : Family := by
  by_contra none
  obtain ⟨m,hm,rate⟩ := frequent law none wide
  obtain ⟨X,pos,low⟩ := cap m hm
  obtain ⟨p,gt,hp,mod,test⟩ := rate X pos c
  obtain ⟨t,ht,a,n,lo,fit,size,small⟩ := low p gt hp mod
  exact (not_lt.mpr small) ((test t ht).2 a n lo fit size)

#print axioms rates
#print axioms frequent
#print axioms from_fifth
#print axioms from_interval
end BCert.Late
