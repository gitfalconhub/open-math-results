import RunIdentity

/-! Charge whole runs to an earlier word u, with an optional predicate
g on rises. Only edges a through a+m-1 of u are used. -/
namespace BCert.Row12.Horizon
open Classical BCert.Window BCert.Window.Runs
noncomputable section
variable {v w u g : Word} {a n r e m : Nat}

def validRise (v u g : Word) (e r : Nat) : Prop :=
  g r ∧ ¬v r ∧ ¬touches v u e (r+1)

def omitRise (v u g : Word) (e r : Nat) :=
  bit (¬u r ∧ u (r+1) ∧ ¬validRise v u g e r)

def omitHead (v u : Word) (e a : Nat) := bit (u a ∧ touches v u e a)

def retainRise (v u g : Word) (e r : Nat) :=
  bit (¬u r ∧ u (r+1) ∧ validRise v u g e r)

theorem budgetEdge (v u g : Word) (e r : Nat) :
    retainRise v u g e r + omitRise v u g e r = rising u r := by
  by_cases p : validRise v u g e r <;>
    by_cases q : ¬u r ∧ u (r+1) <;>
    simp [retainRise,omitRise,rising,bit,p,q]

theorem budgetSum (v u g : Word) (e a m : Nat) :
    total (retainRise v u g e) a m + total (omitRise v u g e) a m = total (rising u) a m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have edge := budgetEdge v u g e (a+m)
    rw [total,total,total]
    omega

theorem budgetLeft (v u : Word) (e a : Nat) :
    novel v u e a + omitHead v u e a = bit (u a) := by
  by_cases x : u a <;> by_cases y : touches v u e a <;> simp [novel,omitHead,bit,x,y]

theorem budgetNovel (clip : m ≤ n)
    (pay : ∀ r, a ≤ r → r < a+n → 0 < novelRise v w e r →
      r < a+m ∧ ¬u r ∧ u (r+1) ∧ validRise v u g e r) :
    total (novelRise v w e) a n ≤ total (retainRise v u g e) a m := by
  have tail (l : Nat) (fit : l ≤ n-m) : total (novelRise v w e) (a+m) l = 0 := by
    induction l with
    | zero => rfl
    | succ l ih =>
      have z : novelRise v w e (a+m+l)=0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        have bad := (pay (a+m+l) (by omega) (by omega) pos).1
        omega
      rw [total,ih (by omega),z]
  rw [splitCost clip,tail _ (by omega),Nat.add_zero]
  have front (l : Nat) (fit : l ≤ m) :
      total (novelRise v w e) a l ≤ total (retainRise v u g e) a l := by
    induction l with
    | zero => exact Nat.le_refl _
    | succ l ih =>
      have prev := ih (by omega)
      have edge : novelRise v w e (a+l) ≤ retainRise v u g e (a+l) := by
        by_cases pos : 0 < novelRise v w e (a+l)
        · have used := (pay (a+l) (by omega) (by omega) pos).2
          have on : retainRise v u g e (a+l)=1 := if_pos used
          rw [on]
          unfold novelRise bit
          split <;> omega
        omega
      rw [total,total]
      omega
  exact front _ (Nat.le_refl _)

/-- The gains use earlier data alone. Mergers, an initial connection,
and an added terminal one can each only improve the bound. -/
theorem runDiscount {h : Nat} (clip : m ≤ n)
    (up : ∀ r, a ≤ r → r ≤ a+n → v r → w r)
    (first : novel v w (a+n) a ≤ novel v u (a+n) a + h)
    (pay : ∀ r, a ≤ r → r < a+n → 0 < novelRise v w (a+n) r →
      r < a+m ∧ ¬u r ∧ u (r+1) ∧ validRise v u g (a+n) r) :
    changes w a n + bit (w (a+n) ∧ ¬v (a+n)) + joined v w (a+n) a +
      2*total (mergedGap v w (a+n)) a n + omitHead v u (a+n) a +
      2*total (omitRise v u g (a+n)) a m ≤
    changes v a n + changes u a m + bit (u (a+m)) + h := by
  have identity := runIdentity up
  have costs := budgetNovel clip pay
  have rises := budgetSum v u g (a+n) a m
  have head := budgetLeft v u (a+n) a
  have endp := count_eq u a m
  unfold runCount at endp
  omega

end
end BCert.Row12.Horizon
open BCert.Row12.Horizon
#print axioms budgetEdge
#print axioms budgetSum
#print axioms budgetLeft
#print axioms budgetNovel
#print axioms runDiscount
