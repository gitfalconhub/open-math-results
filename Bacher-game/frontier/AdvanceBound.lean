import AdvanceReset

/-! Sufficiently many previous rows are synchronized just before
    the new odd slab. -/
namespace BCert.Advance
open Field
variable {L : Field} {m b j : Nat}

def count (m : Nat) := 2*((m+12)/6)

theorem round (hm : 9 ≤ m) (om : m%2=1) :
    4 ≤ count m ∧ count m % 2 = 0 ∧ m+7 ≤ 3*count m ∧
    3*count m ≤ m+11 ∧ count m < m-1 := by
  unfold count
  omega

/-- The ordinary synchronized step and the even step are kept as
    parameters so this local lemma does not depend on game definitions. -/
structure Prior (L : Field) : Prop where
  seed : ∀ t ≥ 43, Regular L 8 t
  push : ∀ {i n : Nat}, 2 ≤ i → i%2=0 → 2*i<n →
    (∀ t ≥ n, Regular L (i-1) t) → ∀ t ≥ n+1, Regular L i t
  single : ∀ {i a : Nat}, 9 ≤ i → i%2=1 → 4 ≤ a → a%2=0 → a<i-1 →
    (∀ t ≥ i*(a-1), Regular L (i-1) t) → ∀ t ≥ i*a, Regular L i t

theorem enough (hm : 9 ≤ m) : 2*(m+1)<m*count m := by
  have a := Nat.mul_le_mul_left m (show 4 ≤ count m by unfold count;omega)
  omega

theorem margin (hm : 11 ≤ m) (upper : m+1 ≤ 2*count m) :
    (m-2)*count (m-2)+1 ≤ m*(count m-1) := by
  have ha : count (m-2) ≤ count m := by unfold count;omega
  have hb := Nat.mul_le_mul_left (m-2) ha
  rw [Nat.sub_mul m 2 (count m)] at hb
  rw [Nat.mul_sub,Nat.mul_one]
  have hd := Nat.mul_le_mul_right (count m) (show 2 ≤ m by omega)
  omega

theorem fullOdd (R : Laws L) (A : Prior L) (hm : 9 ≤ m) (om : m%2=1)
    (hj : m*count m ≤ j) : Regular L m j := by
  induction m using Nat.strongRecOn generalizing j with
  | ind m ih =>
    obtain ⟨hb,eb,lo,hi,sm⟩ := round hm om
    have older (i : Nat) (w : i<m) (big : 9 ≤ i) (odd : i%2=1) :
        ∀ t ≥ i*count i+1, Regular L (i+1) t := by
      exact A.push (by omega) (by omega) (enough big)
        (fun _ ht => ih i w big odd ht)
    by_cases close : m+1 ≤ 2*count m
    · apply A.single hm om hb eb sm _ j hj
      intro t ht
      by_cases a : m=9
      · subst m
        exact A.seed _ (Nat.le_trans (by decide : 43 ≤ 9*(count 9-1)) ht)
      have g := margin (by omega : 11 ≤ m) close
      have p := older (m-2) (by omega) (by omega) (by omega) t (by omega)
      rwa [show m-2+1=m-1 by omega] at p
    have h17 : 17 ≤ m := by unfold count at *;omega
    have h8 : 8 ≤ count m := by unfold count;omega
    have h : 2*count m ≤ m-1 := by omega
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
        exact ih (m-2) (by omega) (by omega) (by omega) (by omega)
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
    apply p.reset R prev _ hj
    have c : ∀ x ≥ m*count m, Regular L (m-1) x := by
      intro x hx
      apply prev
      have w := p.toZone.space
      rw [Nat.sub_mul]
      omega
    have d := toggleD R (by omega : 3 ≤ m) om hb eb sm c
      (Nat.le_refl _) (by rw [Nat.mul_succ];omega)
    exact fun y => (by rw [Nat.mul_mod,eb,Nat.mul_zero];decide :
      ¬(m*count m)%2=1) (d.mp y)

theorem fullEven (R : Laws L) (A : Prior L) (hm : 9 ≤ m) (om : m%2=1)
    (hj : m*count m+1 ≤ j) : Regular L (m+1) j :=
  A.push (by omega) (by omega) (enough hm) (fun _ hx => fullOdd R A hm om hx) j hj

#print axioms fullOdd
#print axioms fullEven
end BCert.Advance
