import RelayCount
namespace BCert.CrossLag
open Row12 Window Window.Runs
noncomputable section
variable {L : Set Pos} {r t a n : ℕ}

theorem ready (hr : 5 ≤ r) (ha : 1 ≤ a) :
    Early.onset (2*r) ≤ Travel.slot r (Early.horizon r) a := by
  have h := Nat.mul_le_mul_right (2*Early.horizon r) (by omega : 2*r-1 ≤ 2*r)
  unfold Early.onset Travel.slot
  simp only [if_neg (by omega : ¬2*r ≤ 2),if_neg (by omega : ¬2*r ≤ 4),
    if_neg (by omega : ¬2*r ≤ 6),if_neg (by omega : ¬2*r ≤ 8),
    if_neg (by omega : ¬(2*r)%2=1),Early.count_eq hr]
  omega

theorem stable (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) : Travel.sample L r t a ↔ last L r a := by
  induction ht with
  | refl => rfl
  | @step t ht ih =>
    have eq : Travel.slot r (t+1) a = Travel.slot r t a + 2*(2*r) := by
      unfold Travel.slot;ring
    have low := ready hr ha
    have e : Early.onset (2*r) ≤ Travel.slot r t a := by
      have p := Nat.mul_le_mul_left (2*r) (Nat.mul_le_mul_left 2 ht)
      unfold Travel.slot at low ⊢
      omega
    unfold Travel.sample
    rw [eq]
    exact (Early.shifts law (by omega : 0 < 2*r) e).1.trans ih

theorem inverted (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) :
    Travel.sample L r t (a+r) ↔ ¬last L r a := by
  have low := ready hr ha
  have p := Nat.mul_le_mul_left (2*r) (Nat.mul_le_mul_left 2 ht)
  have e : Early.onset (2*r) ≤ Travel.slot r t (a+r) := by
    unfold Travel.slot at low ⊢
    omega
  have q := Early.settled law (by omega) e
  have ev : Travel.slot r t (a+r)%2=0 := by
    unfold Travel.slot
    rw [Nat.mul_assoc]
    omega
  rw [Phase,if_neg (by omega),if_neg (by omega)] at q
  have eq : Travel.slot r t (a+r)-2*r=Travel.slot r t a := by unfold Travel.slot;omega
  rw [←stable law hr ha ht]
  unfold Travel.sample
  rw [q.1,eq]

theorem complementary (law : IsPSet L) (hr : 5 ≤ r) (ha : 1 ≤ a)
    (ht : Early.horizon r ≤ t) :
    rising (Travel.sample L r t) a + rising (Travel.sample L r t) (a+r) =
      delta (last L r) a := by
  rw [rising,rising,show a+r+1=a+1+r by omega,
      inverted law hr ha ht,inverted law hr (by omega : 1 ≤ a+1) ht,
      stable law hr ha ht,stable law hr (by omega : 1 ≤ a+1) ht]
  by_cases x : last L r a <;> by_cases y : last L r (a+1) <;> simp [bit,delta,x,y]

#print axioms ready
#print axioms stable
#print axioms inverted
#print axioms complementary
end
end BCert.CrossLag
