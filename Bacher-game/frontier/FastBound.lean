import FastReset
import AdvanceBound

/-!
The count is twice the ceiling of (m+3)/6. We retain the
earlier-block clearance, which can be useful for variation even
at sites where the whole phase has yet to stabilize.
-/
namespace BCert.Advance.Fast
open Field
variable {L : Field} {m b j : Nat}

def count (m : Nat) := 2*((m+8)/6)

theorem round (hm : 17 ≤ m) (om : m%2=1) :
    8 ≤ count m ∧ count m % 2 = 0 ∧ m+3 ≤ 3*count m ∧
    3*count m ≤ m+7 ∧ 2*count m ≤ m-1 := by
  unfold count
  omega

def Seed (L : Field) :=
  ∀ m, 7 ≤ m → m ≤ 15 → m%2=1 → ∀ j ≥ m*count m, Regular L m j

theorem enough (hm : 7 ≤ m) : 2*(m+1)<m*count m := by
  have a := Nat.mul_le_mul_left m (show 4 ≤ count m by unfold count;omega)
  omega

theorem ready (R : Laws L) (A : Prior L) (seed : Seed L)
    (hm : 7 ≤ m) (om : m%2=1) :
    (∀ j ≥ m*count m, Regular L m j) ∧
    (17 ≤ m → ∀ x, m*(count m-1)<x → x%2=0 → ¬E L m x) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases start : m ≤ 15
    · exact ⟨seed m hm start om,fun h => by omega⟩
    have h17 : 17 ≤ m := by omega
    obtain ⟨h8,eb,lo,_,h⟩ := round h17 om
    have sm : count m < m-1 := by omega
    have older (i : Nat) (w : i<m) (big : 7 ≤ i) (odd : i%2=1) :
        ∀ t ≥ i*count i+1, Regular L (i+1) t :=
      A.push (by omega) (by omega) (enough big) (ih i w big odd).1
    have prev : ∀ x ≥ (m-2)*count m+1, Regular L (m-1) x := by
      intro x hx
      have c := Nat.mul_le_mul_left (m-2)
        (show count (m-2) ≤ count m by unfold count;omega)
      have p := older (m-2) (by omega) (by omega) (by omega) x (by omega)
      rwa [show m-2+1=m-1 by omega] at p
    have p : Sync L m (count m) := by
      refine ⟨⟨h17,om,h8,eb,lo,h⟩,?_,?_,?_⟩
      · intro x hx
        have a := Nat.mul_le_mul_left (m-2)
          (show count (m-2) ≤ count m by unfold count;omega)
        exact (ih (m-2) (by omega) (by omega) (by omega)).1 x (by omega)
      · intro x hx
        have c := Nat.mul_le_mul_left (m-4)
          (show count (m-4) ≤ count m by unfold count;omega)
        have cmp : (m-3)*count m = (m-4)*count m + count m := by
          rw [← Nat.succ_mul,show (m-4).succ=m-3 by omega]
        have p' := older (m-4) (by omega) (by omega) (by omega) x (by omega)
        rwa [show m-4+1=m-3 by omega] at p'
      · intro x hx
        rw [show count m-2=count (m-6) by unfold count;omega] at hx
        have p' := older (m-6) (by omega) (by omega) (by omega) x hx
        rwa [show m-6+1=m-5 by omega] at p'
    have c : ∀ x ≥ m*count m, Regular L (m-1) x := by
      intro x hx
      apply prev
      have w := p.toZone.space
      rw [Nat.sub_mul]
      omega
    have d := toggleD R (by omega : 3 ≤ m) om (by omega) eb sm c
      (Nat.le_refl _) (by rw [Nat.mul_succ];omega)
    have start : ¬D L m (m*count m) := fun y =>
      (by rw [Nat.mul_mod,eb,Nat.mul_zero];decide : ¬(m*count m)%2=1) (d.mp y)
    have result := p.reset R prev start
    exact ⟨result.2,fun _ => result.1⟩


theorem fullEven (R : Laws L) (A : Prior L) (s : Seed L) (hm : 7 ≤ m) (om : m%2=1)
    (hj : m*count m+1 ≤ j) : Regular L (m+1) j :=
  A.push (by omega) (by omega) (enough hm) (ready R A s hm om).1 j hj

#print axioms round
#print axioms ready
#print axioms fullEven
end BCert.Advance.Fast
