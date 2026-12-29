import FlowLine

/-!
A simultaneous extension of FlowCourse.advance and FlowBoth.empty.
Use a common center 60*(x+1). Labels g are 1 through 6 and the
primitive index for g is (60/g)*(x+1)-1. The first two labels fit
the existing two-row path after the other four have been treated.
-/
namespace BCert.Row12.Neighbors.Six
open Progression UnitRows PairWindow
variable {L : Set Pos} {x y d f g b n : ℕ}

def label (d f : ℕ) : Prop := 1≤d ∧ d≤6 ∧ d*f=60
def ix (f x : ℕ) := f*x+(f-1)

theorem label.pos (h : label d f) : 0<f := by
  by_contra no
  have := h.2.2
  rw [show f=0 by omega,Nat.mul_zero] at this
  omega

theorem plus (h : label d f) (x : ℕ) : ix f x + 1 = f*(x+1) := by
  have := h.pos
  unfold ix
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem common (h : label d f) (x : ℕ) : d*(ix f x+1)=60*(x+1) := by
  rw [plus h,←Nat.mul_assoc,h.2.2]

theorem transportIx (f : ℕ) (e : x ≡ y [MOD n]) : ix f x ≡ ix f y [MOD n] :=
  (e.mul_left f).add_right _

structure Curve where
  m : ℕ
  a : ℕ
  cut : ℕ
  pos : 0 < m
  even : 2 ∣ m
  unit : ∀ g b, label g b → (ix b a).Coprime m

def Curve.has (s : Curve) (x : ℕ) := s.cut < x ∧ x ≡ s.a [MOD s.m]
def Curve.refines (s t : Curve) := ∀ x, s.has x → t.has x
variable {s : Curve}

theorem Curve.units (h : s.has x) (lab : label d f) : (ix f x).Coprime s.m :=
  (transportIx f h.2).gcd_eq.trans (s.unit _ _ lab)

theorem Curve.odd (h : s.has x) (lab : label d f) : ix f x % 2 = 1 :=
  Nat.odd_iff.mp (Nat.coprime_two_right.mp ((units h lab).of_dvd_right s.even))

def Hit (L : Set Pos) (d f x : ℕ) :=
  ∃ z r : ℕ, (∀ g b, label g b → (ix b z).Coprime (ix f x)) ∧
    ix f z ≡ r [MOD ix f x] ∧ 0<r ∧ r%2=1 ∧
    pair (ix f x) r ∈ L ∧ Probe L d (ix f x) r

theorem advance (law : IsPSet L) (lab : label d f) (h : s.has x) (entry : Hit L d f x) :
    ∃ t : Curve, t.refines s ∧ ∀ y, t.has y → x<y ∧
      Good (members [4*(d*ix f y),4*(d*ix f x),2,1]) := by
  obtain ⟨z,r,all,eq,pr,odd,both⟩ := entry
  have unit := Curve.units h lab
  have ok := Curve.odd h lab
  obtain ⟨a,old,new⟩ := Nat.chineseRemainder unit.symm s.a z
  let t : Curve := ⟨s.m*(ix f x),a,s.cut+x+spot d (ix f x) r,
    Nat.mul_pos s.pos (by omega),dvd_mul_of_dvd_left s.even _,
    fun g b l => Nat.Coprime.mul_right
      ((transportIx b old).gcd_eq.trans (s.unit g b l))
      ((transportIx b new).gcd_eq.trans (all g b l))⟩
  have ref : t.refines s := by
    rintro y ⟨gt,em⟩
    change s.cut+x+spot d (ix f x) r<y at gt
    exact ⟨by omega,(Nat.ModEq.of_mul_right (ix f x) em).trans old⟩
  refine ⟨t,ref,?_⟩
  intro y hy
  have gy := hy.1
  change s.cut+x+spot d (ix f x) r<y at gy
  have ny : y ≡ z [MOD ix f x] := (Nat.ModEq.of_mul_left s.m hy.2).trans new
  have eo : ix f y ≡ r [MOD 2] := (Curve.odd (ref y hy) lab).trans odd.symm
  have ey : ix f y ≡ r [MOD 2*(ix f x)] :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ok))).mp
        ⟨eo,(transportIx f ny).trans eq⟩
  have up : y ≤ ix f y := by
    have := Nat.mul_le_mul_right y lab.pos
    unfold ix
    omega
  exact ⟨by omega,carry lab.1 (by omega) (by omega) ey ((test law lab.1 (by omega) pr).mpr both)⟩

theorem empty (law : IsPSet L) (none : ¬Family) (s : Curve) (lab : label d f) :
    ∃ t : Curve, t.refines s ∧ ∀ k, t.has k → ¬ Hit L d f k := by
  classical
  by_contra missing
  let State := {t : Curve // t.refines s}
  have next : ∀ t : State, ∃ x : ℕ × State,
      t.val.has x.1 ∧ x.2.val.refines t.val ∧
      ∀ y, x.2.val.has y → x.1<y ∧
        Good (members [4*(d*ix f y),4*(d*ix f x.1),2,1]) := by
    intro t
    have some : ∃ k, t.val.has k ∧ Hit L d f k := by
      by_contra no
      exact missing ⟨t.val,t.property,fun k hk e => no ⟨k,hk,e⟩⟩
    obtain ⟨k,hk,e⟩ := some
    obtain ⟨u,sub,good⟩ := advance law lab hk e
    exact ⟨(k,⟨u,fun y hy => t.property y (sub y hy)⟩),hk,sub,good⟩
  let pick (t : State) := Classical.choose (next t)
  let st (i : ℕ) := Nat.rec (motive := fun _ => State) ⟨s,fun _ h => h⟩
    (fun _ t => (pick t).2) i
  let v (i : ℕ) := (pick (st i)).1
  have step (i : ℕ) : (st i).val.has (v i) ∧
      (st (i+1)).val.refines (st i).val ∧
      ∀ y, (st (i+1)).val.has y → v i<y ∧
        Good (members [4*(d*ix f y),4*(d*ix f (v i)),2,1]) :=
    Classical.choose_spec (next (st i))
  have nested (i j : ℕ) (ij : i≤j) : (st j).val.refines (st i).val := by
    induction j, ij using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih => exact fun k h => ih k ((step j).2.1 k h)
  have good (i j : ℕ) (ij : i<j) := (step i).2.2 (v j)
    (nested (i+1) j ij (v j) (step j).1)
  apply none
  refine ⟨fun i => 4*(d*ix f (v i)),?_,?_,fun i j ij => (good i j ij).2⟩
  · intro i j ij
    have h := Nat.mul_lt_mul_of_pos_left (good i j ij).1 lab.pos
    exact Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_right h (f-1)) lab.1 |>
      fun lt => Nat.mul_lt_mul_of_pos_left lt (by decide : 0<4)
  intro i
  have h := Nat.mul_le_mul_right (v i) lab.pos
  have l := (step i).1.1
  have a := Nat.mul_le_mul_right (ix f (v i)) lab.1
  change 2 < 4*(d*ix f (v i))
  unfold ix at *
  omega

#print axioms advance
#print axioms empty
end BCert.Row12.Neighbors.Six
