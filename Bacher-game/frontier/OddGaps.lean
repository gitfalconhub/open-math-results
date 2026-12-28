import DigitPool
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Consecutive marked sites at odd distance force a change.
Although neighboring gaps can share a site, they never share an edge. -/
namespace BCert.Box
open Finset
open scoped Classical

noncomputable def gapSet (mark : ℕ → Prop) (a n g : ℕ) :=
  (Ico a (a+n)).filter fun r =>
    r+(2*g+1) ≤ a+n ∧ mark r ∧ mark (r+(2*g+1)) ∧
      ∀ u, 0 < u → u < 2*g+1 → ¬mark (r+u)

variable {mark y : ℕ → Prop} {a n g h r s e : ℕ}

private theorem outsideGap (hr : r ∈ gapSet mark a n g) (ms : mark s)
    (lt : r < s) : r+(2*g+1) ≤ s := by
  by_contra no
  have off := (mem_filter.mp hr).2.2.2.2 (s-r) (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : r ≤ s)] at off
  exact off ms

/-- The left endpoint of an edge determines its enclosing gap uniquely. -/
theorem gapUnique (hr : r ∈ gapSet mark a n g) (hs : s ∈ gapSet mark a n h)
    (rl : r ≤ e) (ru : e < r+(2*g+1)) (sl : s ≤ e) (su : e < s+(2*h+1)) :
    r = s ∧ g = h := by
  have mr := (mem_filter.mp hr).2.2
  have ms := (mem_filter.mp hs).2.2
  have eq : r = s := by
    rcases lt_trichotomy r s with lt|eq|lt
    · have := outsideGap hr ms.1 lt
      omega
    · exact eq
    · have := outsideGap hs mr.1 lt
      omega
  have l := outsideGap hr ms.2.1 (by omega)
  have u := outsideGap hs mr.2.1 (by omega)
  exact ⟨eq, by omega⟩

theorem gapChange
    (force : ∀ r, a ≤ r → r ≤ a+n → mark r → (y r ↔ r%2=0))
    (hr : r ∈ gapSet mark a n g) :
    ∃ e, r ≤ e ∧ e < r+(2*g+1) ∧ ¬(y e ↔ y (e+1)) := by
  obtain ⟨window, hi, mr, mend, _⟩ := mem_filter.mp hr
  have lo := (mem_Ico.mp window).1
  by_contra no
  have same (i : ℕ) (le : i ≤ 2*g+1) : y r ↔ y (r+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply (ih (by omega)).trans
      by_contra bad
      exact no ⟨r+i, by omega, by omega, bad⟩
  have eq := (force _ lo (by omega) mr).symm.trans
    ((same (2*g+1) le_rfl).trans (force _ (by omega) hi mend))
  by_cases parity : r%2=0
  · have := eq.mp parity
    omega
  · exact parity (eq.mpr (by omega))

/-- Count all odd gap lengths in the given range simultaneously. -/
theorem sumGaps {mark y : ℕ → Prop} {a n L : ℕ}
    (force : ∀ r, a ≤ r → r ≤ a+n → mark r → (y r ↔ r%2=0)) :
    (∑ g ∈ range L, (gapSet mark a n g).card) ≤
      ((Ico a (a+n)).filter fun r => ¬(y r ↔ y (r+1))).card := by
  let gaps := (range L).sigma (α := fun _ => ℕ) (gapSet mark a n)
  let pick (p : Σ _ : ℕ, ℕ) := Classical.epsilon fun e =>
    p.2 ≤ e ∧ e < p.2+(2*p.1+1) ∧ ¬(y e ↔ y (e+1))
  have hp (p) (h : p ∈ gaps) :
      p.2 ≤ pick p ∧ pick p < p.2+(2*p.1+1) ∧ ¬(y (pick p) ↔ y (pick p+1)) :=
    Classical.epsilon_spec (gapChange force (mem_sigma.mp h).2)
  have count : gaps.card = ∑ g ∈ range L, (gapSet mark a n g).card :=
    card_sigma _ _
  rw [← count]
  apply card_le_card_of_injOn pick
  · intro p h
    obtain ⟨lo, hi, diff⟩ := hp p h
    have win := mem_filter.mp (mem_sigma.mp h).2
    have low := (mem_Ico.mp win.1).1
    have high := win.2.1
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, diff⟩
  · rintro ⟨g,r⟩ h ⟨j,s⟩ k eq
    have l := hp _ h
    have u := hp _ k
    rw [← eq] at u
    have he : r = s ∧ g = j :=
      gapUnique (mem_sigma.mp h).2 (mem_sigma.mp k).2 l.1 l.2.1 u.1 u.2.1
    rw [he.1, he.2]

#print axioms gapUnique
#print axioms gapChange
#print axioms sumGaps
end BCert.Box
