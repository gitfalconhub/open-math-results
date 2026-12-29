import BitScanPhase

namespace BCert.BitScan
open Second Classical
noncomputable section
variable {p : Field} {b c i k T a n r : ℕ}

def push (f : ℕ → Tag) (x : Tag) : Tag :=
  let base := if x.root=0 then zero else f (x.root-1)
  if x.flip then opp base else base

theorem pushAtom (f : ℕ → Tag) (j : ℕ) : push f (atom j) = f j := by
  simp [push,atom]

theorem pushZero (f : ℕ → Tag) : push f zero = zero := by rfl

theorem pushOpp (f : ℕ → Tag) (x : Tag) : push f (opp x) = opp (push f x) := by
  obtain ⟨a,b⟩ := x
  cases b <;> simp [push,opp]

theorem opposite {x y : Tag} (r : x.root=y.root) (s : x.flip≠y.flip) :
    y = opp x := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change a=c at r
  subst c
  cases b <;> cases d <;> simp_all [opp]

theorem mergeZeroL (A : Prop) (j : ℕ) (y : Tag) (on : A) :
    merge j A zero y = opp y := by simp [merge,zero,on]

theorem mergeOffL (A : Prop) (j : ℕ) (y : Tag) :
    merge j A (opp zero) y = zero := by simp [merge,opp,zero]

theorem mergeZeroR (A : Prop) (j : ℕ) (x : Tag) (on : A) :
    merge j A x zero = opp x := by
  obtain ⟨r,b⟩ := x
  by_cases z : r=0
  · subst r; cases b <;> simp [merge,zero,on,opp]
  simp [merge,zero,on,z]

theorem mergeOffR (A : Prop) (j : ℕ) (x : Tag) :
    merge j A x (opp zero) = zero := by
  simp [merge,opp,zero]

theorem sameNor (A : Prop) (j : ℕ) (x : Tag) (on : A) :
    merge j A x x = opp x := by
  obtain ⟨r,b⟩ := x
  by_cases z : r=0
  · subst r; cases b <;> simp [merge,zero,on,opp]
  simp [merge,on,z]

theorem oppNor (A : Prop) (j : ℕ) (x : Tag) :
    merge j A x (opp x) = zero := by
  obtain ⟨r,b⟩ := x
  by_cases z : r=0
  · subst r; cases b <;> simp [merge,zero,opp]
  cases b <;> simp [merge,z,opp]

/-- Any simplification remains valid under a substitution for the old labels. -/
theorem substitute (f : ℕ → Tag) (j : ℕ) (A : Prop) (x y : Tag)
    (value : f j = merge j A (push f x) (push f y)) :
    push f (merge j A x y) = f j := by
  by_cases on : A
  · by_cases a : x.root=0
    · obtain ⟨r,b⟩ := x
      change r=0 at a
      subst r
      cases b
      · change push f (merge j A zero y) = f j
        change f j=merge j A (push f zero) (push f y) at value
        rw [mergeZeroL _ _ _ on,pushOpp,value,pushZero,mergeZeroL _ _ _ on]
      · change push f (merge j A (opp zero) y) = f j
        change f j=merge j A (push f (opp zero)) (push f y) at value
        rw [mergeOffL,pushZero,value,pushOpp,pushZero,mergeOffL]
    by_cases b : y.root=0
    · obtain ⟨r,u⟩ := y
      change r=0 at b
      subst r
      cases u
      · change push f (merge j A x zero) = f j
        change f j=merge j A (push f x) (push f zero) at value
        rw [mergeZeroR _ _ _ on,pushOpp,value,pushZero,mergeZeroR _ _ _ on]
      · change push f (merge j A x (opp zero)) = f j
        change f j=merge j A (push f x) (push f (opp zero)) at value
        rw [mergeOffR,pushZero,value,pushOpp,pushZero,mergeOffR]
    by_cases h : x.root=y.root
    · by_cases u : x.flip=y.flip
      · have e : x=y := by cases x;cases y;simp_all
        subst y
        rw [sameNor _ _ _ on,pushOpp,value,sameNor _ _ _ on]
      have e := opposite h u
      subst y
      rw [oppNor,pushZero,value,pushOpp,oppNor]
    simp [merge,on,a,b,h,pushAtom]
  rw [value]
  simp [merge,on,pushZero]

#print axioms substitute
end
end BCert.BitScan
