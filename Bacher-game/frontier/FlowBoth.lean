import FlowCourse

/-! Failure forces simultaneous exclusions on one entire progression. -/
namespace BCert.Row12.Neighbors
open Progression
variable {L : Set Pos} {n : ℕ}

theorem empty (law : IsPSet L) (none : ¬Family)
    (s : Path) (b : Bool) :
    ∃ t : Path, t.refines s ∧ ∀ k, t.has k → ¬ Gate L b k := by
  classical
  by_contra missing
  let State := {t : Path // t.refines s}
  have next : ∀ t : State, ∃ x : ℕ × State,
      t.val.has x.1 ∧ x.2.val.refines t.val ∧
      ∀ y, x.2.val.has y → x.1<y ∧ Good (members [4*row b y,4*row b (x.1),2,1]) := by
    intro t
    have some : ∃ k, t.val.has k ∧ Gate L b k := by
      by_contra no
      exact missing ⟨t.val,t.property,fun k hk e => no ⟨k,hk,e⟩⟩
    obtain ⟨k,hk,e⟩ := some
    obtain ⟨u,sub,good⟩ := advance law hk e
    exact ⟨(k,⟨u,fun y hy => t.property y (sub y hy)⟩),hk,sub,good⟩
  let pick (t : State) := Classical.choose (next t)
  let st (i : ℕ) := Nat.rec (motive := fun _ => State) ⟨s,fun _ h => h⟩
    (fun _ t => (pick t).2) i
  let f (i : ℕ) := (pick (st i)).1
  have step (i : ℕ) : (st i).val.has (f i) ∧
      (st (i+1)).val.refines (st i).val ∧
      ∀ y, (st (i+1)).val.has y → f i<y ∧
        Good (members [4*row b y,4*row b (f i),2,1]) :=
    Classical.choose_spec (next (st i))
  have nested (i j : ℕ) (ij : i≤j) : (st j).val.refines (st i).val := by
    induction j, ij using Nat.le_induction with
    | base => exact fun _ h => h
    | succ j _ ih => exact fun k h => ih k ((step j).2.1 k h)
  have good (i j : ℕ) (ij : i<j) := (step i).2.2 (f j)
    (nested (i+1) j ij (f j) (step j).1)
  apply none
  refine ⟨fun i => 4*row b (f i),?_,?_,fun i j ij => (good i j ij).2⟩
  · intro i j ij
    have := (good i j ij).1
    change 4*row b (f i)<4*row b (f j)
    rw [row_eq,row_eq]
    split <;> omega
  intro i
  have := (step i).1.1
  change 2<4*row b (f i)
  rw [row_eq]
  split <;> omega

def Dry (L : Set Pos) (n : ℕ) : Prop := n%2=1 ∧ ¬Gate L false n ∧ ¬Gate L true n

theorem both (law : IsPSet L) (none : ¬Family) (s : Path) :
    ∃ t : Path, t.refines s ∧ ∀ n, t.has n → Dry L n := by
  obtain ⟨u,us,no⟩ := empty law none s false
  obtain ⟨t,tu,nt⟩ := empty law none u true
  exact ⟨t,fun k h => us k (tu k h),fun k h => ⟨Path.odd h true,no k (tu k h),nt k h⟩⟩

/-- Start at -1 so both primitive labels are units. -/
def initial (m : ℕ) (h : 0 < m) (d : 2 ∣ m) (k : ℕ) : Path :=
  have u : (m-1).Coprime m := (Nat.coprime_self_sub_left h).mpr (Nat.coprime_one_left _)
  ⟨m,m-1,k,h,d,u,by rw [show 2*(m-1)+1=m+(m-1) by omega]
                    exact Nat.coprime_self_add_left.mpr u⟩

theorem progress (law : IsPSet L) (none : ¬Family) (m c : ℕ) (pos : 0 < m) (d : 2 ∣ m) :
    ∃ t : Path, ∀ n, t.has n → c < n ∧ m ∣ n+1 ∧ Dry L n := by
  obtain ⟨t,sub,ok⟩ := both law none (initial m pos d c)
  refine ⟨t,fun n hn => ⟨(sub n hn).1,?_,ok n hn⟩⟩
  have e : n ≡ m-1 [MOD m] := (sub n hn).2
  have f := e.add_right 1
  rw [Nat.sub_add_cancel pos] at f
  exact Nat.modEq_zero_iff_dvd.mp (f.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl m)))

#print axioms empty
#print axioms both
#print axioms progress
end BCert.Row12.Neighbors
