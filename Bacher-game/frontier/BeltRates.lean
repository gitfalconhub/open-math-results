import BeltGame
import SweepQuarter

/-! An earlier lower bound on every sufficiently wide subinterval of
a suffix, and a whole-row consequence. Both assume failure of Family. -/
namespace BCert.Late
open Window Row12 Row12.Warm Row12.Travel Row12.Powers Row12.UnitRows Row12.Progression
variable {L : Set Pos} {k a n M D X : ℕ}

theorem paid (law : IsPSet L) (big : 37 ≤ k) (res : k%3=1)
    (forced : Third L k D M) (lo : k/3+2 ≤ a) (fit : a+n < k) (wide : k ≤ n^D) :
    M*n ≤ (3*M+1)*(changes (Travel.sample L k (k/3-1)) a n+1) := by
  have g := forced a n (by omega) fit wide
  rw [←sameCount] at g
  exact g.trans (Nat.mul_le_mul_left _ (cap law big res lo fit))

theorem margin {v n : ℕ} (pos : 0<X) (long : 40*(X+1) ≤ n)
    (z : (2*X)*n ≤ (3*(2*X)+1)*(v+1)) :
    X*n < (3*X+1)*v := by
  have large : 6*X+1 < v := by
    by_contra bad
    have h := Nat.mul_le_mul_left (2*X) long
    have e := Nat.mul_le_mul_left (3*(2*X)+1) (show v+1≤6*X+2 by omega)
    ring_nf at h e z
    omega
  ring_nf at z ⊢
  omega

theorem localRate (law : IsPSet L) (big : 37 ≤ k) (res : k%3=1) (pos : 0<X)
    (forced : Third L k D (2*X)) (lo : k/3+2 ≤ a) (fit : a+n < k)
    (long : 40*(X+1) ≤ n) (wide : k ≤ n^D) :
    X*n < (3*X+1)*changes (Travel.sample L k (k/3-1)) a n :=
  margin pos long (paid law big res forced lo fit wide)

theorem whole (law : IsPSet L) (pos : 0<X) (big : 300*(X+1) ≤ k)
    (res : k%3=1) (forced : Third L k 2 (6*X)) :
    2*X*(k-2) < (9*X+1)*changes (Travel.sample L k (k/3-1)) 1 (k-2) := by
  let a := k/3+2
  let n := k-1-a
  let v := changes (Travel.sample L k (k/3-1)) 1 (k-2)
  have wide : k ≤ n^2 := by
    rw [sq]
    exact le_trans (by unfold n a;omega : k≤2*n)
      (Nat.mul_le_mul_right n (by unfold n a;omega : 2≤n))
  have fit : a+n < k := by unfold n a;omega
  have z := paid law (by omega) res forced (le_refl a) fit wide
  have sub : changes (Travel.sample L k (k/3-1)) a n ≤ v := by
    have h := Sweep.portions (Travel.sample L k (k/3-1)) (a:=1) (n:=0)
      (by unfold a;omega : 1+2*0 ≤ a) (by omega : a<k) le_rfl
    exact le_trans (Nat.le_add_left _ _) h
  have bound := z.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right sub 1))
  have len := Nat.mul_le_mul_left (2*X) (by unfold n a;omega : 2*(k-2)≤3*n+4)
  have b : 2*(6*X)*(k-2) ≤ (9*(6*X)+3)*v+13*(6*X)+3 := by
    ring_nf at len bound ⊢
    omega
  have strong : 26*X+1 < v := by
    by_contra small
    have start := Nat.mul_le_mul_left (2*(6*X)) (show 300*X+298 ≤ k-2 by omega)
    have stop := Nat.mul_le_mul_left (9*(6*X)+3) (le_of_not_gt small)
    ring_nf at start stop b
    omega
  change 2*X*(k-2)<(9*X+1)*v
  ring_nf at b ⊢
  omega

#print axioms paid
#print axioms margin
#print axioms localRate
#print axioms whole
end BCert.Late
