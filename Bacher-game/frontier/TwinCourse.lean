import QuickProbe

/-! Simultaneously protect the two rows k and k+2. Refinements keep
    both rows in reduced residue classes, so either row can be used
    for the next selection. -/
namespace BCert.Row12.Ends
open Progression UnitRows PairWindow
variable {L : Set Pos} {k c r n : ℕ}

structure Course where
  m : ℕ
  a : ℕ
  cut : ℕ
  pos : 0 < m
  even : 2 ∣ m
  left : a.Coprime m
  right : (a+2).Coprime m

def Course.has (s : Course) (k : ℕ) : Prop :=
  s.cut < k ∧ k ≡ s.a [MOD s.m]

def Course.refines (s t : Course) : Prop := ∀ k, s.has k → t.has k

variable {s t : Course}

theorem Course.units (h : s.has k) :
    k.Coprime s.m ∧ (k+2).Coprime s.m :=
  ⟨h.2.gcd_eq.trans s.left,(h.2.add_right 2).gcd_eq.trans s.right⟩

theorem Course.odd (h : s.has k) : k%2=1 :=
  Nat.odd_iff.mp (Nat.coprime_two_right.mp ((units h).1.of_dvd_right s.even))

theorem Course.atSide (h : s.has k) (side : c=0 ∨ c=2) :
    (k+c).Coprime s.m ∧ (k+c)%2=1 := by
  have odd := Course.odd h
  obtain ⟨l,r'⟩ := Course.units h
  rcases side with rfl|rfl
  · exact ⟨l,odd⟩
  exact ⟨r',by omega⟩

theorem Course.above (s : Course) (b : ℕ) : ∃ k, b<k ∧ s.has k := by
  refine ⟨s.a+s.m*(b+s.cut+1),?_,?_,Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl⟩
  all_goals
    have a := Nat.mul_le_mul_right (b+s.cut+1) s.pos
    omega

/-- The offset z is in the lower row's coordinates. -/
def Entry (L : Set Pos) (k c : ℕ) :=
  ∃ z r : ℕ, z.Coprime (k+c) ∧ (z+2).Coprime (k+c) ∧
    r ≡ z+c [MOD k+c] ∧ 0<r ∧ r%2=1 ∧
    pair (k+c) r ∈ L ∧ Probe L 1 (k+c) r

theorem advance (law : IsPSet L) (side : c=0 ∨ c=2)
    (h : s.has k) (entry : Entry L k c) :
    ∃ t : Course, t.refines s ∧ ∀ y, t.has y → k<y ∧
      Good (members [4*(y+c),4*(k+c),2,1]) := by
  obtain ⟨z,r,l,rr,eq,pr,odd,both⟩ := entry
  obtain ⟨unit,ok⟩ := Course.atSide h side
  obtain ⟨a,old,new⟩ := Nat.chineseRemainder unit.symm s.a z
  let t : Course := ⟨s.m*(k+c),a,s.cut+k+spot 1 (k+c) r,
    Nat.mul_pos s.pos (by omega),dvd_mul_of_dvd_left s.even _,
    Nat.Coprime.mul_right (old.gcd_eq.trans s.left) (new.gcd_eq.trans l),
    Nat.Coprime.mul_right ((old.add_right 2).gcd_eq.trans s.right)
      ((new.add_right 2).gcd_eq.trans rr)⟩
  have ref : t.refines s := by
    rintro y ⟨gt,em⟩
    change s.cut+k+spot 1 (k+c) r<y at gt
    exact ⟨by omega,(Nat.ModEq.of_mul_right (k+c) em).trans old⟩
  refine ⟨t,ref,?_⟩
  intro y hy
  have gy := hy.1
  change s.cut+k+spot 1 (k+c) r<y at gy
  have ny : y ≡ z [MOD k+c] := (Nat.ModEq.of_mul_left s.m hy.2).trans new
  have eo : y+c ≡ r [MOD 2] := ((Course.atSide (ref y hy) side).2).trans odd.symm
  have ey : y+c ≡ r [MOD 2*(k+c)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ok))).mp
        ⟨eo,(ny.add_right c).trans eq.symm⟩
  have p := carry (by decide : 0<1) (by omega : 0<k+c) (by omega : spot 1 (k+c) r < y+c)
    ey ((test law (by decide : 0<1) (by omega) pr).mpr both)
  simp only [Nat.one_mul] at p
  exact ⟨by omega,p⟩

/-- Without a family there is a refinement on which the given side
    has no protected entry. -/
theorem empty (law : IsPSet L) (none : ¬Family)
    (s : Course) (side : c=0 ∨ c=2) :
    ∃ t : Course, t.refines s ∧ ∀ k, t.has k → ¬ Entry L k c := by
  classical
  by_contra missing
  let State := {t : Course // t.refines s}
  have next : ∀ t : State, ∃ x : ℕ × State,
      t.val.has x.1 ∧ x.2.val.refines t.val ∧
      ∀ y, x.2.val.has y → x.1<y ∧ Good (members [4*(y+c),4*(x.1+c),2,1]) := by
    intro t
    have some : ∃ k, t.val.has k ∧ Entry L k c := by
      by_contra no
      exact missing ⟨t.val,t.property,fun k hk e => no ⟨k,hk,e⟩⟩
    obtain ⟨k,hk,e⟩ := some
    obtain ⟨u,sub,good⟩ := advance law side hk e
    exact ⟨(k,⟨u,fun y hy => t.property y (sub y hy)⟩),hk,sub,good⟩
  let pick (t : State) := Classical.choose (next t)
  let st (i : ℕ) := Nat.rec (motive := fun _ => State) ⟨s,fun _ h => h⟩
    (fun _ t => (pick t).2) i
  let f (i : ℕ) := (pick (st i)).1
  have step (i : ℕ) : (st i).val.has (f i) ∧
      (st (i+1)).val.refines (st i).val ∧
      ∀ y, (st (i+1)).val.has y → f i<y ∧
        Good (members [4*(y+c),4*(f i+c),2,1]) :=
    Classical.choose_spec (next (st i))
  have nested (i j : ℕ) (ij : i≤j) : (st j).val.refines (st i).val := by
    induction j, ij using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih => exact fun k h => ih k ((step j).2.1 k h)
  have good (i j : ℕ) (ij : i<j) := (step i).2.2 (f j)
    (nested (i+1) j ij (f j) (step j).1)
  apply none
  refine ⟨fun i => 4*(f i+c),?_,?_,fun i j ij => (good i j ij).2⟩
  · intro i j ij
    have := (good i j ij).1
    change 4*(f i+c)<4*(f j+c)
    omega
  intro i
  have := (step i).1.1
  change 2<4*(f i+c)
  omega

theorem both (law : IsPSet L) (none : ¬Family) (s : Course) :
    ∃ t : Course, t.refines s ∧ ∀ k, t.has k → ¬ Entry L k 0 ∧ ¬ Entry L k 2 := by
  obtain ⟨u,us,no⟩ := empty law none s (Or.inl rfl : 0=0 ∨ 0=2)
  obtain ⟨t,tu,nt⟩ := empty law none u (Or.inr rfl : 2=0 ∨ 2=2)
  exact ⟨t,fun k h => us k (tu k h),fun k h => ⟨no k (tu k h),nt k h⟩⟩

#print axioms advance
#print axioms empty
#print axioms both
end BCert.Row12.Ends
