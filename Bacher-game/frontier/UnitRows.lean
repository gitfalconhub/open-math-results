import UnitClass

/-!
A single late hit in every refined odd residue class suffices at one
fixed scale. The sequence has pairwise coprime indices, and it can
be drawn from any specified pool of candidates satisfying the test.
-/
namespace BCert.Row12.UnitRows
open Progression
open PairWindow (pair)
variable {L : Set Pos} {d k r y : ℕ}

private theorem pairPeriod (law : IsPSet L) (pk : 0 < k) (pr : 0 < r) (j : ℕ) :
    pair k (r+2*k*j) ∈ L ↔ pair k r ∈ L := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,show r+(2*k*j+2*k)=r+2*k*j+k+k by omega,
      PairWindow.swap,PairWindow.subtract law _ _ (by omega) pk,
      PairWindow.subtract law _ _ (by omega) pk,PairWindow.swap,not_not,ih]

/-- The pair test and one four-pile test certify all fifteen subsets. -/
theorem test (law : IsPSet L) (pd : 0<d) (pk : 0<k) (pr : 0<r) :
    Accept (d*k) (4*(d*spot d k r)) ↔
      pair k r ∈ L ∧ Probe L d k r := by
  have lt := Nat.mul_lt_mul_of_pos_left (spot_big (r:=r) pd pk) pd
  have eq : pair (d*k) (d*spot d k r) ∈ L ↔ pair k (spot d k r) ∈ L :=
    BacherScaling.scale_iff pd law (pair k (spot d k r))
  rw [Accept,Row12.joint_iff law (Nat.mul_pos pd pk) lt,eq,spot,pairPeriod law pk pr]
  unfold E P Probe
  rw [← Nat.mul_assoc 2 2,← Nat.mul_assoc 2 2]

theorem carry (pd : 0<d) (pk : 0<k) (big : spot d k r < y)
    (eq : y ≡ r [MOD 2*k]) (h : Accept (d*k) (4*(d*spot d k r))) :
    Good (members [4*(d*y),4*(d*k),2,1]) := by
  have same : spot d k r ≡ r [MOD 2*k] :=
    Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add big.le).mp (same.trans eq.symm)
  have bound := spot_late (r:=r) pd pk
  rw [show 4*(d*y)=4*(d*spot d k r)+8*(d*k)*j by rw [hj];ring]
  exact (repeat_add (Nat.mul_pos pd pk) (by unfold Start;omega) j).mpr h

/-- All indices of the resulting family are taken from the original
    course and the specified pool. The coprimality is between indices. -/
def Ladder (A : ℕ → Prop) (s : Course) (d : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ i, s.has (f i) ∧ A (f i)) ∧
    ∀ i j, i < j → (f j).Coprime (f i) ∧
      Good (members [4*(d*f j),4*(d*f i),2,1])

theorem Ladder.family {A : ℕ → Prop} {s : Course} (hd : 0<d)
    (h : Ladder A s d) : Family := by
  obtain ⟨f,inc,all,good⟩ := h
  refine ⟨fun i => 4*(d*f i),?_,?_,fun i j hij => (good i j hij).2⟩
  · intro i j hij
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (inc hij) hd) (by decide)
  intro i
  change 2 < 4*(d*f i)
  have pos := Nat.mul_pos hd (show 0<f i by have := (all i).1.1;omega)
  omega

/-- Success at an odd residue coprime to the index. -/
def Hit (L : Set Pos) (d k : ℕ) : Prop :=
  ∃ r, 0<r ∧ r%2=1 ∧ r.Coprime k ∧ pair k r ∈ L ∧ Probe L d k r

private def Step (A : ℕ → Prop) (d : ℕ) (s t : Course) (k : ℕ) : Prop :=
  s.has k ∧ A k ∧ t.finer s ∧ ∀ y, t.has y → k<y ∧ y.Coprime k ∧
    Good (members [4*(d*y),4*(d*k),2,1])

private theorem advance (law : IsPSet L) (pd : 0<d) (s : Course) {A : ℕ → Prop}
    (hk : s.has k) (a : A k) (h : Hit L d k) : ∃ t, Step A d s t k := by
  obtain ⟨r,pr,odd,u,both⟩ := h
  obtain ⟨t,sub,links⟩ := fixResidue s hk odd u (spot d k r)
  refine ⟨t,hk,a,sub,?_⟩
  intro y hy
  have pk : 0<k := by have := hk.1;omega
  obtain ⟨big,lo,unit,eq⟩ := links y hy
  exact ⟨lo,unit,carry pd pk big eq ((test law pd pk pr).mpr both)⟩

theorem build (law : IsPSet L) (pd : 0<d) {A : ℕ → Prop} {s : Course}
    (supply : ∀ t : Course, t.finer s → ∃ k, t.has k ∧ A k ∧ Hit L d k) :
    Ladder A s d := by
  classical
  let State := {t : Course // t.finer s}
  have next : ∀ t : State, ∃ p : ℕ × State, Step A d t.val p.2.val p.1 := by
    intro t
    obtain ⟨k,hk,a,hit⟩ := supply t.val t.property
    obtain ⟨u,h⟩ := advance law pd t.val hk a hit
    exact ⟨(k,⟨u,Course.trans t.property h.2.2.1⟩),h⟩
  let pick (t : State) := Classical.choose (next t)
  let st (i : ℕ) := Nat.rec (motive := fun _ => State) ⟨s,Course.self s⟩
    (fun _ t => (pick t).2) i
  let f (i : ℕ) := (pick (st i)).1
  have move (i : ℕ) : Step A d (st i).val (st (i+1)).val (f i) :=
    Classical.choose_spec (next (st i))
  have nest (i j : ℕ) (le : i≤j) : (st j).val.finer (st i).val := by
    induction j, le using Nat.le_induction with
    | base => exact Course.self _
    | succ j _ ih => exact Course.trans ih (move j).2.2.1
  have paired (i j : ℕ) (ij : i<j) : f i < f j ∧ (f j).Coprime (f i) ∧
      Good (members [4*(d*f j),4*(d*f i),2,1]) :=
    (move i).2.2.2 _ (Course.inheritIndex (nest (i+1) j ij) (move j).1)
  exact ⟨f,fun {i j} hij => (paired i j hij).1,
    fun i => ⟨Course.inheritIndex (st i).property (move i).1,(move i).2.1⟩,
    fun i j hij => (paired i j hij).2⟩

#print axioms test
#print axioms carry
#print axioms build
#print axioms Ladder.family
end BCert.Row12.UnitRows
