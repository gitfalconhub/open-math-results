import LeastOddStart
import SharpDouble

/- The least larger odd start for two doubled pairs in Bacher's game. -/
namespace BCert.UpperStart
open DoublePeriod LeastStart

variable {p q j n : ℕ}

def Both (p q : ℕ) : Prop := Good (members [p,2*p,q,2*q])

private theorem pair_test (op : p%2=1) (oq : q%2=1) (ne : p≠q) (g : Both p q) :
    Allows p q ∧ Allows p (2*q) := by
  constructor
  · refine ⟨by simp;omega,?_⟩
    intro L law U hn hu
    apply g L law U hn
    intro x hx
    have H := hu hx
    simp [members] at H ⊢
    tauto
  · refine ⟨by simp;omega,?_⟩
    intro L law U hn hu
    apply g L law U hn
    intro x hx
    have H := hu hx
    simp [members] at H ⊢
    tauto

def Checked (p q : ℕ) : Prop := (p=19 ∧ q=73) ∨ stop p q ∨ stop q p

def Row (j n : ℕ) : Prop :=
  ∀ i<n, Checked (17+2*i) (17+2*j)

def Grid (n : ℕ) : Prop := ∀ j<n, Row j j

theorem empty (j : ℕ) : Row j 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem next (s : Row j n) (h : Checked (17+2*n) (17+2*j)) : Row j (n+1) := by
  intro i hi
  by_cases eq : i=n
  · subst i;exact h
  exact s _ (by omega)

theorem initial : Grid 0 := fun _ h => False.elim (Nat.not_lt_zero _ h)
theorem advance (s : Grid j) (h : Row j j) : Grid (j+1) := by
  intro i hi
  by_cases eq : i=j
  · subst i;exact h
  exact s _ (by omega)

/-- All small starts are covered by the earlier unbounded theorem. Only the
    triangle of odd starts 17 ≤ p < q ≤ 73 remains to be tested. -/
theorem reduced (checked : Grid 29) (op : p%2=1) (oq : q%2=1) (lt : p<q)
    (g : Both p q) (small : q≤73) : p=19 ∧ q=73 := by
  have low := lower_bound op oq lt.ne g
  have check := checked ((q-17)/2) (by omega) ((p-17)/2) (by omega)
  rw [show 17+2*((q-17)/2)=q by omega,show 17+2*((p-17)/2)=p by omega] at check
  rcases check with ans|h|h
  · exact ans
  · exact False.elim (h (pair_test op oq lt.ne g))
  have flip : Both q p := by
    intro L law U hn hu
    apply g L law U hn
    intro x hx
    have H := hu hx
    simp [members] at H ⊢
    tauto
  exact False.elim (h (pair_test oq op lt.ne' flip))

#print axioms reduced
end BCert.UpperStart
