import OddThree
import Scaling
import Rigidity

/- Reduction of every subset at the arbitrary common scale k to the
   two pair tests and W(x)=P(a,3a+1,x). -/
namespace BCert.OddFamily
open Multiset
open PairWindow (pair)
open EvenRay (triple)
open OddRow (FromOdd Bridge)
variable {L : Set Pos} {a d k x J : ℕ}

def Pass (k a d x : ℕ) : Prop := Good (members [k*x,k*d,k*a])

def Agree (L : Set Pos) (a d x : ℕ) : Prop :=
  x%2=0 ∧ (pair x d ∈ L ↔ triple L a d x)

private theorem single (law : IsPSet L) (z : ℕ) : z ::ₘ 0 ∈ L := by
  rw [law]
  rintro _ ⟨u,v,sel,_⟩
  have small := card_le_card sel
  simp at small

theorem pair_ok (law : IsPSet L) (oa : a%2=1) (hd : d=3*a+1) : pair d a ∈ L := by
  have pa : 0<a := by omega
  have no : pair 1 a ∉ L := by
    have e := PairWindow.scaled_pair law (by decide : 0<1) pa
    rw [Nat.mul_one] at e
    exact fun h => (by omega : ¬a%2=0) (e.mp h)
  have y := (PairWindow.subtract law 1 a (by decide) pa).mpr no
  have h := PairWindow.shift_pair law pa (by omega : 0<1+a) 1
  rw [show 1+a+2*a*1=d by omega] at h
  exact h.mpr y

theorem bridge (law : IsPSet L) (oa : a%2=1) (hd : d=3*a+1) (bound : d≤J)
    (prev : FromOdd L a (2*a+1) J) : Bridge L a d J := by
  apply OddRow.bridge law oa (by omega) (by omega) bound (Or.inr ⟨by omega,pair_ok law oa hd⟩)
  rwa [show d-a=2*a+1 by omega]

private theorem scaled_pair (law : IsPSet L) (hk : 0<k) (x y : ℕ) :
    pair (k*x) (k*y) ∈ L ↔ pair x y ∈ L :=
  BacherScaling.scale_iff hk law (pair x y)

theorem base (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1) :
    Good (members [k*d,k*a]) := by
  have ne : k*d ≠ k*a := fun h => by have := Nat.mul_left_cancel hk h;omega
  have empty : Good (members []) := by
    intro _ _ U nonempty sub
    obtain ⟨z,hz⟩ := nonempty
    exact False.elim (List.not_mem_nil (sub hz))
  rw [extension_tests law [k*a] (by simp) (by simp [ne]),
    extension_tests law [] (by simp) (by simp), List.sublists_nil,List.sublists_singleton]
  simp only [List.forall_mem_cons]
  exact ⟨⟨empty,single law _,by simp⟩,single law _,
    (scaled_pair law hk d a).mpr (pair_ok law oa hd),by simp⟩

theorem pass_iff (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (high : d<x) :
    Pass k a d x ↔ pair x d ∈ L ∧ triple L a d x ∧ pair x a ∈ L := by
  have inj : Function.Injective (k*·) := fun _ _ h => Nat.mul_left_cancel hk h
  have ne : k*d ≠ k*a := fun h => by have := inj h;omega
  have f : k*x ∉ [k*d,k*a] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (u|u) <;> have := inj u <;> omega
  have t : k*x ::ₘ k*d ::ₘ k*a ::ₘ 0 ∈ L ↔ triple L a d x :=
    BacherScaling.scale_iff hk law (x ::ₘ d ::ₘ a ::ₘ 0)
  unfold Pass
  rw [extension_tests law [k*d,k*a] (by simp [ne]) f,
    show [k*d,k*a].sublists = [[],[k*d],[k*a],[k*d,k*a]] from rfl]
  simp only [List.forall_mem_cons]
  constructor
  · rintro ⟨_,_,p,q,r,_⟩
    exact ⟨(scaled_pair law hk x d).mp p,t.mp r,(scaled_pair law hk x a).mp q⟩
  · rintro ⟨p,r,q⟩
    exact ⟨base law hk oa hd,single law _,(scaled_pair law hk x d).mpr p,
      (scaled_pair law hk x a).mpr q,t.mpr r,by simp⟩

private theorem toggles {P : ℕ → Prop}
    (flip : ∀ i, P (x+d*i+d) ↔ ¬P (x+d*i)) (i : ℕ) :
    P (x+d*i) ↔ (i%2=0 ↔ P x) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,flip,ih,
      show (i+1)%2=0 ↔ ¬(i%2=0) by omega]
    by_cases p : P x <;> simp [p]

theorem lift_iff (law : IsPSet L) (hk : 0<k) (oa : a%2=1) (hd : d=3*a+1)
    (bound : d≤J) (cols : Bridge L a d J) (high : J<x) (i : ℕ) :
    Pass k a d (x+d*i) ↔
      Agree L a d x ∧ (i%2=0 ↔ pair x d ∈ L) ∧ pair (x+d*i) a ∈ L := by
  have ev : (x+d*i)%2=x%2 := OddRow.parity_add (by omega) i
  rw [pass_iff law hk oa hd (by omega : d<x+d*i)]
  unfold Agree
  by_cases e : x%2=0
  · have p (j : ℕ) : pair (x+d*j+d) d ∈ L ↔ pair (x+d*j) d ∉ L :=
      PairWindow.subtract law _ d (by omega) (by omega)
    have t (j : ℕ) : triple L a d (x+d*j+d) ↔ ¬triple L a d (x+d*j) :=
      cols.flip _ (by omega) ((OddRow.parity_add (by omega : d%2=0) j).trans e)
    rw [toggles (P:=fun z => pair z d ∈ L) p i,toggles (P:=triple L a d) t i]
    by_cases q : pair x d ∈ L <;> by_cases v : triple L a d x <;>
      by_cases r : i%2=0 <;> simp [e,q,v,r]
  have no := cols.gone.2 (x+d*i) (by omega) (by omega)
  simp [e,no]

#print axioms bridge
#print axioms base
#print axioms lift_iff
end BCert.OddFamily
