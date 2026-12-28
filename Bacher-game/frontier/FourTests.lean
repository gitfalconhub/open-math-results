import EndpointChoice

namespace BCert.Window.Packing
open Runs
open Classical
noncomputable section

def Four (B : Nat → Nat) (L U : Word) (a n K : Nat) :=
  ∀ l r, First B L a l → Last B L (a+n) r →
    2*(pack B L (cutOut U l r) a (n+1)).size ≤ K + penalty l + penalty r

variable {B : Nat → Nat} {L U z f g : Word} {a n K : Nat}

theorem adjacent_inc (mono : ∀ i, a≤i → i<a+n → B i≤B (i+1)) :
    ∀ i, a≤i → i≤a+n → B i≤B (a+n) := by
  intro i lo hi
  have order (j : Nat) (l : i≤j) (u : j≤a+n) : B i≤B j := by
    induction l with
    | refl => exact Nat.le_refl _
    | @step k k0 ih =>
      have le : i≤k := k0
      exact Nat.le_trans (ih (by omega)) (mono k (by omega) u)
  exact order _ hi (Nat.le_refl _)

theorem four_bound (mono : ∀ i, a≤i → i<a+n → B i≤B (i+1))
    (h : Limits L U z) (yes : Four B L U a n K) :
    changes (reads B z) a n ≤ K := by
  obtain ⟨l,fl,left,p⟩ := pick_first h B a
  obtain ⟨r,fr,right,q⟩ := pick_last h B _ (adjacent_inc mono)
  let y := cutOut z l r
  have valid : Limits L (cutOut U l r) y :=
    ⟨fun i on => ⟨h.low i on,allows_low fl fr on⟩,
      fun i b => ⟨h.high i b.1,b.2⟩⟩
  have eq : runCount (reads B z) a n = runCount (reads B y) a n := by
    apply same_count
    intro j lo hi
    constructor
    · exact fun v i low up => ⟨v i low up,p j lo v i low up,q j lo hi v i low up⟩
    exact fun v i low up => (v i low up).1
  have le := bound valid mono
  have price := yes l r fl fr
  have cost := count_eq (reads B z) a n
  omega

theorem four_exact (lu : ∀ i, L i → U i)
    (mono : ∀ i, a≤i → i<a+n → B i≤B (i+1))
    (bt : ∀ r, a≤r → r≤a+n → B r ≤ r) :
    Four B L U a n K ↔ ∀ z, Limits L U z → changes (reads B z) a n ≤ K := by
  refine ⟨fun h _ v => four_bound mono v h,?_⟩
  intro cap l r fl fr
  have keep (i : Nat) (h : L i) : cutOut U l r i := ⟨lu i h,allows_low fl fr h⟩
  obtain ⟨z,valid,full⟩ := sharp keep mono bt
  have u := cap z ⟨valid.low,fun i q => (valid.high i q).1⟩
  have h := endpoint_cost fl fr valid
  have cost := count_eq (reads B z) a n
  omega

theorem same_changes (q : ∀ r, a≤r → r≤a+n → (f r ↔ g r)) :
    changes f a n = changes g a n := by
  have e := same_count q
  have left := count_eq f a n
  have right := count_eq g a n
  rw [q a (by omega) (by omega),q (a+n) (by omega) (by omega)] at left
  omega

#print axioms four_bound
#print axioms four_exact
#print axioms same_changes
end
end BCert.Window.Packing
