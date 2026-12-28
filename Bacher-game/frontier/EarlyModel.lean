/-! A local argument in the three row recurrences. No game-specific
    or arithmetic assumptions about the starting triangle are used. -/
namespace BCert.Advance

structure Field where
  E : Nat → Nat → Prop
  H : Nat → Nat → Prop
  D : Nat → Nat → Prop

open Field

structure Laws (L : Field) : Prop where
  left : ∀ {i j : Nat}, 2 ≤ i → 2*i < j →
    (E L i j ↔ ¬E L (i-1) j ∧ ¬E L i (j-1) ∧ ¬E L i (j-i) ∧ ¬H L i (j-1))
  right : ∀ {i j : Nat}, 2 ≤ i → 2*i < j →
    (D L i j ↔ ¬D L (i-1) j ∧ ¬D L i (j-1) ∧ ¬H L i j)
  middle : ∀ {i j : Nat}, 2 ≤ i → 2*i < j →
    (H L i j ↔ (j/i)%2=1 ∧ ¬D L (i-1) j ∧ ¬H L (i-1) j ∧ ¬H L i (j-1) ∧ ¬E L i j)

def Regular (L : Field) (i t : Nat) :=
  if i%2=1 then
    (E L i t ↔ t%2=1) ∧ (D L i t ↔ t%2=1) ∧ ¬H L i t
  else if t%2=1 then
    ¬E L i t ∧ ¬D L i t ∧ ¬H L i t
  else
    (E L i t ↔ ¬E L i (t-i)) ∧ (H L i t ↔ (t/i)%2=1 ∧ ¬E L i t) ∧
    (D L i t ↔ ¬H L i t)

variable {L : Field} {u i t s a b m j y z : Nat}

def EvenRule (L : Field) (i t : Nat) : Prop :=
  (E L i t ↔ ¬E L i (t-i)) ∧ (H L i t ↔ (t/i)%2=1 ∧ ¬E L i t) ∧
  (D L i t ↔ ¬H L i t)

theorem evenOn (p : Regular L i t) (ev : i%2=0) (et : t%2=0) : EvenRule L i t := by
  unfold EvenRule
  rwa [Regular,if_neg (by omega),if_neg (by omega)] at p

theorem evenOff (p : Regular L i t) (ev : i%2=0) (ot : t%2=1) :
    ¬E L i t ∧ ¬D L i t ∧ ¬H L i t := by
  rwa [Regular,if_neg (by omega),if_pos ot] at p

theorem switchOff (R : Laws L) (hi : 2 ≤ i) (ht : 2*i < t) (q : t/i%2=0) :
    ¬H L i t := by
  intro x
  have := ((R.middle hi ht).mp x).1
  omega

theorem oddRange (_hm : 3 ≤ m) (hb : 4 ≤ b) (eb : b%2=0)
    (lo : m*(b-1) ≤ t) (hi : t < m*b) : (t/m)%2=1 := by
  have e : t/m=b-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      exact lo
    rw [show b-1+1=b by omega,Nat.mul_comm]
    exact hi
  omega


theorem q0 (eb : b%2=0) (lo : i*b ≤ t) (up : t < i*(b+1)) :
    (t/i)%2=0 := by
  have d : t/i=b := Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
  rw [d,eb]

theorem q1 (eb : b%2=1) (lo : i*b ≤ t) (up : t < i*(b+1)) :
    (t/i)%2=1 := by
  have d : t/i=b := Nat.div_eq_of_lt_le (by rwa [Nat.mul_comm]) (by rwa [Nat.mul_comm])
  rw [d,eb]

theorem noPrevious (R : Laws L) (hi : 2 ≤ i) (ht : 2*i < t)
    (q : (t-1)/i%2=1) (x : ¬D L (i-1) (t-1))
    (w : ¬H L (i-1) (t-1)) (l : ¬H L i (t-2))
    (big : 2*i+1 < t) : ¬E L i t := by
  intro e
  have n := (R.left hi ht).mp e
  exact n.2.2.2 ((R.middle hi (by omega : 2*i < t-1)).mpr ⟨q,x,w,l,n.2.1⟩)

theorem dOff (R : Laws L) (hi : 2 ≤ i) (ht : 2*i < t)
    (a : D L (i-1) t) : ¬D L i t ∧ ¬H L i t :=
  ⟨fun d => ((R.right hi ht).mp d).1 a, fun h => ((R.middle hi ht).mp h).2.1 a⟩

theorem hOff (R : Laws L) (hi : 3 ≤ i) (ht : 2*i < t)
    (up : ¬D L (i-2) t) (left : ¬D L (i-1) (t-1)) : ¬H L i t := by
  intro h
  have n := (R.middle (by omega) ht).mp h
  exact n.2.1 ((R.right (by omega) (by omega)).mpr ⟨up,left,n.2.2.1⟩)

theorem toggleD (R : Laws L) (hi : 3 ≤ i) (ev : i%2=1) (hb : 4 ≤ b)
    (eb : b%2=0) (sm : b < i-1)
    (prev : ∀ x ≥ i*b, Regular L (i-1) x)
    (lo : i*b ≤ t) (up : t < i*(b+1)) :
    D L i t ↔ t%2=1 := by
  have bg : 2*i < i*b := by
    have := Nat.mul_le_mul_left i hb
    omega
  have ep : (i*b)%2=0 := by rw [Nat.mul_mod,eb,Nat.mul_zero]
  have inh : D L (i-1) (i*b) := by
    have a := evenOn (prev _ (Nat.le_refl _)) (by omega) ep
    have u : i*b=(i-1)*b+b := by
      rw [Nat.sub_mul,Nat.one_mul,Nat.sub_add_cancel (by
        have := Nat.mul_le_mul_right b (show 1 ≤ i by omega);omega)]
    have q : i*b/(i-1)%2=0 :=
      q0 eb (by omega) (by rw [Nat.mul_succ];omega)
    exact a.2.2.mpr (fun h => (by omega : ¬i*b/(i-1)%2=1) (a.2.1.mp h).1)
  induction t using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=i*b
    · subst x
      exact iff_of_false (dOff R (by omega) bg inh).1 (by omega)
    have prevD := ih (x-1) (by omega) (by omega) (by omega)
    have here := R.right (by omega : 2 ≤ i) (by omega : 2*i < x)
    by_cases odd : x%2=1
    · have no := (evenOff (prev _ lo) (by omega) odd).2.1
      have nh := switchOff R (by omega : 2 ≤ i) (by omega : 2*i<x) (q0 eb lo up)
      exact iff_of_true (here.mpr ⟨no,fun d => (by omega : ¬(x-1)%2=1) (prevD.mp d),nh⟩) odd
    exact iff_of_false (fun h => (here.mp h).2.1 (prevD.mpr (by omega))) odd

#print axioms toggleD
end BCert.Advance
