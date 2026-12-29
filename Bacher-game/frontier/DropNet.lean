import DropPair

/-!
An alternative signed balance for the number of drops on arbitrary
intervals. The price is two directed tests on the preceding row, one
on ordinary entries and one on the odd projection. An initial bit of
that row absorbs both the mixed triple and the leading ordinary event.
-/
namespace BCert.Second.Falling
open Gap
variable {p : Field} {i y : Nat}

/-- At even y, an odd divisor cannot have an odd quotient beginning
at y. Either y-1 and y are open or y and a neighbour are closed. -/
theorem consecutive {m : Nat} (hm : 2 ≤ m) (par : m%2=1)
    (hy : 1 ≤ y) (ev : y%2=0) :
    (((y-1)/m)%2=1 ∧ (y/m)%2=1) ∨
    ((y/m)%2=0 ∧ (((y-1)/m)%2=0 ∨ ((y+1)/m)%2=0)) := by
  have recY : y=m*((y-1)/m)+((y-1)%m+1) := by
    have := Nat.div_add_mod (y-1) m
    omega
  by_cases small : (y-1)%m+1 < m
  · have eq : y/m = (y-1)/m := by
      calc
        y/m = (m*((y-1)/m)+((y-1)%m+1))/m := congrArg (· / m) recY
        _ = _ := by rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt small,Nat.add_zero]
    omega
  have high : (y-1)%m+1=m := by
    have := Nat.mod_lt (y-1) (by omega : 0 < m)
    omega
  have seam : y=m*((y-1)/m+1) := by rw [Nat.mul_succ];omega
  have fact : ((y-1)/m+1)%2=0 := by
    have f := congrArg (· % 2) seam
    change y%2=(m*((y-1)/m+1))%2 at f
    rw [Nat.mul_mod,par,Nat.one_mul,Nat.mod_mod] at f
    exact f.symm.trans ev
  have first : y/m=(y-1)/m+1 := by
    calc
      y/m = (m*((y-1)/m+1)+0)/m := by rw [Nat.add_zero];exact congrArg (· / m) seam
      _ = _ := by rw [Nat.mul_add_div (by omega),Nat.zero_div,Nat.add_zero]
  have last : (y+1)/m=(y-1)/m+1 := by
    calc
      (y+1)/m = (m*((y-1)/m+1)+1)/m := congrArg (fun z => (z+1)/m) seam
      _ = _ := by rw [Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega : 1 < m),Nat.add_zero]
  exact .inr ⟨first.symm ▸ fact,.inr (last.symm ▸ fact)⟩

theorem unrestricted_seam (l : Laws p) (hi : 4 ≤ i) (b : Band i y)
    (ei : i%2=0) (ey : y%2=0) : seam p i y := by
  have := b.room
  rcases consecutive (m:=i-1) (by omega) (by omega) (by omega) ey with ⟨a,c⟩|⟨a,c⟩
  · left
    constructor
    · apply l.ban (by omega)
      rw [show y+i-2=y-1+(i-1) by omega,Nat.add_div_right _ (by omega)]
      omega
    apply l.ban (by omega)
    rw [show y+i-1=y+(i-1) by omega,Nat.add_div_right _ (by omega)]
    omega
  exact .inr ⟨l.ban (by omega) a,c.imp (l.ban (by omega)) (l.ban (by omega))⟩

def hold (p : Field) (i y : Nat) :=
  ¬old p i y ∧ odd p i y ∧ (out p i y ∨ north p i y ∨ north p i (y-2))

noncomputable section

def toll (p : Field) (i y : Nat) :=
  unit (¬north p i y ∧ north p i (y+2)) + unit (¬odd p i y ∧ odd p i (y+2))

private theorem account (c v a u b n w s t : Prop)
    (ban : c → ¬b)
    (pull : c → ¬v → ¬n → ¬u ∧ (¬s → t))
    (exit : ¬c → v → ¬b → ¬w → s → t → u) :
    unit (c ∧ ¬v) + unit (¬u ∧ t ∧ (v ∨ n ∨ b)) ≤
      unit (a ∧ ¬u) + unit (¬a ∧ s ∧ (c ∨ b ∨ w)) +
      (unit (¬b ∧ n) + unit (¬s ∧ t)) := by
  unfold unit
  grind

theorem net (l : Laws p) (d : DLaw p) (hi : 4 ≤ i)
    (b : Band i y) (b' : Band i (y+2)) (sm : seam p i y) :
    unit (out p i y ∧ ¬out p i (y+2)) + unit (hold p i (y+2)) ≤
    unit (old p i y ∧ ¬old p i (y+2)) + unit (hold p i y) + toll p i y := by
  have := b.room
  have pull (on : out p i y) (off : ¬out p i (y+2)) (n : ¬north p i (y+2)) :
      ¬old p i (y+2) ∧ (¬odd p i y → odd p i (y+2)) := by
    have m : p.E i (y+2) := by
      apply Classical.byContradiction
      intro no
      apply off
      refine (outRule l b').mpr ⟨n,?_,no⟩
      rw [show y+2+i-1=y+i+1 by omega]
      exact fun g => ((l.e (by omega) (by omega)).mp g).2.1 on
    refine ⟨(enter l b' m).1,?_⟩
    intro z
    apply Classical.byContradiction
    intro q
    have free : ¬signal p i y := fun e => e.elim (fun a => n a.2) (fun a => q a.2)
    exact z (force l d hi b b' on off free).2.1
  unfold hold toll
  rw [Nat.add_sub_cancel]
  exact account _ _ _ _ _ _ _ _ _ (fun u => ((outRule l b).mp u).1) pull
    (oddExit l d b b' hi sm)

/-- One ordinary test at the left endpoint. -/
theorem balance_left (l : Laws p) (b : Band i y) :
    unit (hold p i y) + unit (old p i y) ≤
      unit (out p i y) + unit (¬p.E (i-1) (y+i-1)) := by
  have := b.row
  have := b.room
  have barrier (up : p.E (i-1) (y+i-1)) :
      ¬north p i y ∧ ¬north p i (y-2) ∧ (old p i y → out p i y) := by
    have n : ¬north p i y := fun a => ((l.e (by omega) (by omega)).mp a).2.1 up
    have w := ((l.e (by omega) (by omega)).mp up).2.1
    rw [show y+i-1-1=y-2+i by omega] at w
    refine ⟨n,w,?_⟩
    intro oldOn
    exact (outRule l b).mpr ⟨n,fun m => ((l.e (by omega) (by omega)).mp m).1 up,
      fun e => (enter l b e).1 oldOn⟩
  by_cases e : p.E (i-1) (y+i-1)
  · obtain ⟨a,c,f⟩ := barrier e
    unfold hold unit
    simp only [if_neg (not_not_intro e)]
    grind
  unfold hold unit
  simp only [if_pos e]
  grind

theorem balance_right (p : Field) (i y : Nat) :
    unit (out p i y) ≤
      unit (hold p i y) + unit (old p i y) + unit (¬odd p i y) := by
  unfold hold unit
  grind

#print axioms unrestricted_seam
#print axioms net
#print axioms balance_left
#print axioms balance_right

end
end BCert.Second.Falling
