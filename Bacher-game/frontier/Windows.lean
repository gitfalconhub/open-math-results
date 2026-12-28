/-!
A deterministic variation estimate for a row evolving by local
constraints. No probability model is assumed. Distinct affected
edges are counted only once even over an arbitrary number of steps.
-/
namespace BCert.Window
open Classical
noncomputable section
abbrev Word := Nat → Prop

def delta (v : Word) (s : Nat) := if v s ↔ v (s+1) then 0 else 1

def total (c : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total c a n + c (a+n)

def changes (v : Word) (a n : Nat) := total (delta v) a n

theorem mono {c : Nat → Nat} {a l h : Nat} (le : l≤h) :
    total c a l ≤ total c a h := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [total]; omega

theorem splitCost {c : Nat → Nat} {a l h : Nat} (le : l≤h) :
    total c a h = total c a l + total c (a+l) (h-l) := by
  induction le with
  | refl => simp [total]
  | @step i hi ih =>
    have h : l ≤ i := hi
    rw [total,ih,show i+1-l=i-l+1 by omega,total,show a+l+(i-l)=a+i by omega,Nat.add_assoc]

theorem edge {c : Nat → Nat} {a l h : Nat} (lt : l<h) :
    total c a l + c (a+l) ≤ total c a h :=
  mono (l:=l+1) lt

theorem constant {v : Word} {a l h : Nat} (le : l≤h)
    (free : changes v a h=changes v a l) : v (a+l) ↔ v (a+h) := by
  induction le with
  | refl => exact Iff.rfl
  | @step i hi ih =>
    have m := mono (c:=delta v) (a:=a) hi
    unfold changes at free
    rw [total] at free
    have p : delta v (a+i)=0 := by omega
    unfold delta at p
    split at p
    · rename_i eq
      exact (ih (by unfold changes;omega)).trans eq
    omega

/-- A budget must spend two units between any two high sites
    separated by a low one. -/
def Pays (v : Word) (a n : Nat) (c : Nat → Nat) :=
  ∀ l m h, l<m → m<h → h≤n → v (a+l) → ¬v (a+m) → v (a+h) →
    total c a l + 2 ≤ total c a h

variable {v : Word} {a n : Nat} {c : Nat → Nat}

theorem paid_high (p : Pays v a n c) :
    ∀ j, j≤n → v (a+j) → changes v a j ≤ total c a j + (if v a then 0 else 1) := by
  let b := if v a then 0 else 1
  have aux (j : Nat) (h : j≤n) :
      (v (a+j) ∧ changes v a j ≤ total c a j + b) ∨
      (¬v (a+j) ∧
       ((changes v a j + 1 ≤ total c a j + b) ∨
         ∃ l, l<j ∧ v (a+l) ∧ ¬v (a+(l+1)) ∧ changes v a j ≤ total c a l + b + 1)) := by
    induction j with
    | zero =>
      by_cases f : v a
      · exact Or.inl ⟨f,by simp [changes,total]⟩
      exact Or.inr ⟨f,Or.inl (by simp [changes,total,b,f])⟩
    | succ j ih =>
      have w := mono (a:=a) (c:=c) (show j≤j+1 by omega)
      have d : changes v a (j+1) =
          changes v a j + (if v (a+j) ↔ v (a+(j+1)) then 0 else 1) := rfl
      rcases ih (by omega) with ⟨x,hx⟩|⟨x,hx⟩
      · by_cases y : v (a+(j+1))
        · refine Or.inl ⟨y,?_⟩
          simp only [if_pos (iff_of_true x y)] at d
          omega
        refine Or.inr ⟨y,Or.inr ⟨j,by omega,x,y,?_⟩⟩
        split at d <;> omega
      by_cases y : v (a+(j+1))
      · refine Or.inl ⟨y,?_⟩
        rcases hx with u|⟨l,r,s,t,u⟩
        · split at d <;> omega
        have z := p l (l+1) (j+1) (by omega) (by omega) h s t y
        split at d <;> omega
      simp only [if_pos (iff_of_false x y),Nat.add_zero] at d
      refine Or.inr ⟨y,?_⟩
      rcases hx with u|⟨l,r,s,t,u⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨l,by omega,s,t,by omega⟩
  intro j hj x
  exact ((aux j hj).resolve_right (fun t => t.1 x)).2

theorem paid (p : Pays v a n c) :
    changes v a n ≤ total c a n + (if v a then 0 else 1) + (if v (a+n) then 0 else 1) := by
  have all (j : Nat) (h : j≤n) :
      changes v a j ≤ total c a j + (if v a then 0 else 1) + (if v (a+j) then 0 else 1) := by
    induction j with
    | zero => simp [changes,total]
    | succ j ih =>
      by_cases y : v (a+(j+1))
      · rw [if_pos y,Nat.add_zero]
        exact paid_high p _ h y
      have z := ih (by omega)
      have w := mono (a:=a) (c:=c) (show j≤j+1 by omega)
      have d : changes v a (j+1) =
          changes v a j + (if v (a+j) ↔ v (a+(j+1)) then 0 else 1) := rfl
      rw [if_neg y]
      by_cases x : v (a+j)
      · rw [if_pos x] at z
        split at d <;> omega
      rw [if_neg x] at z
      rw [if_pos (iff_of_false x y)] at d
      omega
  exact all n (Nat.le_refl _)

#print axioms paid
end
end BCert.Window
