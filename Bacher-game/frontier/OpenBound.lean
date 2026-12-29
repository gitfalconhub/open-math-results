import OpenSum

namespace BCert.OpenGaps
open Window Window.Runs Second GapCut Classical
noncomputable section

/-! The interval estimate has coefficient one on each mixed change.
If both upper rows change at the same place only one is counted. -/
def price (p : Field) (r a n : Nat) :=
  total (pulses (p.H r)) (a-1) (n+3) +
    total (signal p r) a n

variable {p : Field} {r a n : Nat}

theorem residual_bound (l : Laws p) (d : DLaw p) (hr : 5 ≤ r) (ha : 2*r < a)
    (g : ∀ j, j ≤ n → openAt r (a+j)) :
    total (remains p r) a (n+1) ≤ total (signal p r) a n + 1 := by
  apply separated (still p r) (above p r)
  intro i j lt le u v
  obtain ⟨z,lo,hi,loud⟩ := between l d hr (by omega) (g i (by omega)) u
    (by omega) (g j le) v
  refine ⟨z-a,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega)]
  exact loud

theorem bound (l : Laws p) (d : DLaw p) (hr : 5 ≤ r) (ha : 2*r < a)
    (g : ∀ j, j ≤ n → openAt r (a+j)) :
    total (count (p.E r)) a (n+1) ≤ 1 + price p r a n := by
  have low := local_bounds l (by omega) ha n
  have high := residual_bound l d hr ha g
  unfold price
  omega

theorem no_pair (l : Laws p) (hr : 3 ≤ r) (ha : 2*r<a)
    (g : openAt r a) (top : ¬p.H (r-1) (a+1)) (top' : ¬p.H (r-1) (a+2))
    (d : DLaw p) : ¬still p r a := by
  intro s
  obtain ⟨u,v⟩ := upper_pair l hr ha g s
  rcases adjacentZ l d (by omega) (by omega) u v with z|z
  · exact top z.1
  exact top' z.2

theorem only_current (l : Laws p) (d : DLaw p) (hr : 3 ≤ r) (ha : 2*r<a)
    (g : ∀ j, j ≤ n → openAt r (a+j))
    (silent : ∀ z, a < z → z ≤ a+n+2 → ¬p.H (r-1) z) :
    total (count (p.E r)) a (n+1) ≤ total (pulses (p.H r)) (a-1) (n+3) := by
  have zero : ∀ m, m ≤ n+1 → total (remains p r) a m=0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro le
      have no := no_pair l hr (by omega) (g m (by omega))
        (silent _ (by omega) (by omega)) (silent _ (by omega) (by omega)) d
      rw [total,ih (by omega)]
      simp [remains,bit,no]
  have b := local_bounds l (by omega) ha n
  rw [zero _ (by omega),Nat.zero_add] at b
  exact b

theorem border (l : Laws p) (hr : 2 ≤ r) (ha : 2*r<a) :
    bit (left (p.E r) (a+r-1)) + bit (left (p.E r) (a+r)) ≤ 1 := by
  by_cases t : left (p.E r) (a+r-1)
  · have no : ¬left (p.E r) (a+r) := fun u => ((l.e hr (by omega)).mp u.1).2.1 t.1
    simp [bit,t,no]
  simp only [bit,if_neg t,Nat.zero_add]
  split <;> decide

theorem across_bound (l : Laws p) (d : DLaw p) (hr : 5 ≤ r) (ha : 2*r<a)
    (g : ∀ j, j ≤ r-2 → openAt r (a+j)) :
    across (p.E r) r a ≤ 2 + price p r a (r-2) := by
  have z := bound l d hr ha g
  rw [show r-2+1=r-1 by omega] at z
  unfold count at z
  have u := border l (by omega) ha
  unfold across
  omega

#print axioms bound
#print axioms only_current
#print axioms across_bound
end
end BCert.OpenGaps
