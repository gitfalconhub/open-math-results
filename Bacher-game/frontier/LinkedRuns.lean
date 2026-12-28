import RunStep

/-!
Each connected stretch of possible ones can contribute at most
one final run if a surviving pair keeps its intervening sites.
No estimate on the lengths or the number of steps is needed.
-/
namespace BCert.Window.Runs
open Classical
noncomputable section

def linked (e : Word) (l h : Nat) := ∀ i, l ≤ i → i < h → e i

def segments (z e : Word) (a n : Nat) :=
  bit (z a) + total (fun j => bit (z (j+1) ∧ ¬e j)) a n

def spare (f z e : Word) (a r : Nat) :=
  z r ∧ ∀ l, a ≤ l → l ≤ r → linked e l r → ¬f l

variable {a n r l : Nat} {f z e : Word}

theorem linked_more (q : linked e l r) (edge : e r) : linked e l (r+1) := by
  intro i lo hi
  by_cases eq : i=r
  · rwa [eq]
  exact q i lo (by omega)

theorem spare_off (h : spare f z e a r) (lo : a ≤ r) : ¬f r :=
  h.2 r lo (Nat.le_refl _) (fun i _ _ => by omega)

theorem segment_bound
    (includeF : ∀ r, a ≤ r → r ≤ a+n → f r → z r)
    (fromZ : ∀ r, a ≤ r → r < a+n → e r → z r)
    (solid : ∀ l r, a ≤ l → l ≤ r → r < a+n → linked e l (r+1) →
      f l → f (r+1) → f r) :
    runCount f a n + bit (spare f z e a (a+n)) ≤ segments z e a n := by
  induction n with
  | zero =>
    have q : f a → z a := includeF a (by omega) (by omega)
    have s : spare f z e a a → ¬f a := fun h => spare_off h (by omega)
    have t : spare f z e a a → z a := fun h => h.1
    by_cases x : f a
    · simp [runCount,segments,total,bit,x,q x,show ¬spare f z e a a from fun h => s h x]
    by_cases b : spare f z e a a
    · simp [runCount,segments,total,bit,x,b,t b]
    simp [runCount,segments,total,bit,x,b]
  | succ n ih =>
    have prev := ih (fun r lo hi => includeF r lo (by omega))
      (fun r lo hi => fromZ r lo (by omega))
      (fun l r lo hi up => solid l r lo hi (by omega))
    let r := a+n
    have right : f (r+1) → z (r+1) := includeF _ (by unfold r;omega) (by unfold r;omega)
    have use : (¬f r ∧ f (r+1)) ∨ spare f z e a (r+1) →
        spare f z e a r ∨ (z (r+1) ∧ ¬e r) := by
      intro h
      by_cases edge : e r
      · left
        refine ⟨fromZ r (by unfold r;omega) (by unfold r;omega) edge,?_⟩
        intro j lo hi path start
        have path' := linked_more path edge
        rcases h with u|u
        · exact u.1 (solid j r lo hi (by unfold r;omega) path' start u.2)
        exact u.2 j lo (by omega) path' start
      exact .inr ⟨h.elim (fun b => right b.2) (fun b => b.1),edge⟩
    have pay : rising f r + bit (spare f z e a (r+1)) ≤
        bit (spare f z e a r) + bit (z (r+1) ∧ ¬e r) := by
      have off := fun h : spare f z e a (r+1) => spare_off h (by unfold r;omega : a ≤ r+1)
      unfold rising bit
      split
      · rename_i up
        rw [if_neg (fun h => off h up.2)]
        rcases use (.inl up) with b|b <;> simp [b]
      split
      · rename_i s
        rcases use (.inr s) with b|b <;> simp [b]
      omega
    unfold r at pay
    unfold runCount segments at prev ⊢
    rw [total,total,←Nat.add_assoc a n 1]
    omega

theorem component_changes
    (includeF : ∀ r, a ≤ r → r ≤ a+n → f r → z r)
    (fromZ : ∀ r, a ≤ r → r < a+n → e r → z r)
    (solid : ∀ l r, a ≤ l → l ≤ r → r < a+n → linked e l (r+1) →
      f l → f (r+1) → f r) :
    changes f a n + bit (f a) + bit (f (a+n)) ≤ 2*segments z e a n := by
  have h := segment_bound includeF fromZ solid
  rw [← count_eq]
  omega

#print axioms segment_bound
#print axioms component_changes
end
end BCert.Window.Runs
