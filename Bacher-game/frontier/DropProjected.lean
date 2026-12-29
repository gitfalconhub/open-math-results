import DropKeys
import DropTrace

/-! A union bound over all updates, with a subtraction for drops
that have disappeared. Neither the intermediate nor the final
target row is needed to compute the upper bound with no subtraction. -/
namespace BCert.Row12.Falling
open Travel BCert.Row12.Warm Early Progression BCert.Second
open BCert.Second.Gap (unit)
open scoped Classical
variable {L : Set Pos} {k j a n r s t u v x y : ℕ}

open Finset
open BCert.Window (Word changes)

noncomputable def downs (w : Word) (a n : ℕ) :=
  (Ico a (a+n)).filter (edge w)

noncomputable def keys (L : Set Pos) (k t u a n : ℕ) :=
  (Ico (a-1) (a+n)).filter (seen L k t u)

theorem count_down (w : Word) (a n : ℕ) :
    changes w a n + unit (w a) = 2*(downs w a n).card + unit (w (a+n)) := by
  have e (i : ℕ) : (downs w a i).card = Window.Directed.drops w a i := by
    induction i with
    | zero => simp [downs,Window.Directed.drops,Window.total]
    | succ i ih =>
      have h : Ico a (a+(i+1)) = insert (a+i) (Ico a (a+i)) := by
        ext z
        simp only [mem_Ico,mem_insert]
        omega
      have ne : a+i ∉ downs w a i := by simp [downs]
      have s : Window.Directed.drops w a (i+1) =
          Window.Directed.drops w a i + unit (edge w (a+i)) := rfl
      rw [s,downs,h,filter_insert]
      change (if edge w (a+i) then insert (a+i) (downs w a i)
        else downs w a i).card = _
      split <;> rename_i x <;> simp [ne,ih,BCert.Second.Gap.unit,x]
  rw [e]
  exact Window.Directed.drop_formula w a n

theorem apart {w : Word} (p : edge w r) (q : edge w s) (ne : r ≠ s) :
    r+2 ≤ s ∨ s+2 ≤ r := by
  have g : r ≠ s+1 := fun h => q.2 (h ▸ p.1)
  have f : s ≠ r+1 := fun h => p.2 (h ▸ q.1)
  omega

theorem inject {w : Word} {d z : Finset ℕ}
    (g : ∀ i ∈ d, edge w i ∧ ∃ b ∈ z, b ≤ i ∧ i ≤ b+1) :
    d.card ≤ z.card := by
  let p (i : ℕ) := if h : i ∈ d then Classical.choose (g i h).2 else 0
  have spec (i : ℕ) (h : i ∈ d) :
      p i ∈ z ∧ p i ≤ i ∧ i ≤ p i+1 := by
    unfold p
    rw [dif_pos h]
    exact Classical.choose_spec (g i h).2
  apply card_le_card_of_injOn p
  · exact fun i h => (spec i h).1
  intro i hi j hj eq
  have l := (spec i hi).2
  have u := (spec j hj).2
  by_contra ne
  have gap := apart (g i hi).1 (g j hj).1 ne
  omega

theorem projected (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+n < k) :
    (downs (Travel.sample L k u) a n \ downs (Travel.sample L k t) a n).card ≤
      (keys L k t u a n).card := by
  apply inject (w:=Travel.sample L k u)
  intro r h
  obtain ⟨p,q⟩ := mem_sdiff.mp h
  obtain ⟨v,e⟩ := mem_filter.mp p
  have lo := mem_Ico.mp v
  have old : ¬edge (Travel.sample L k t) r := fun x => q (mem_filter.mpr ⟨v,x⟩)
  obtain ⟨j,b,l,m,f,g,sig,_⟩ := from_new law hk ht le (by omega) (by omega) e old
  exact ⟨e,b,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,j,l,m,sig⟩,f,g⟩

private theorem balance (p q : Finset ℕ) :
    p.card + (q \ p).card = q.card + (p \ q).card := by
  have h (x y : Finset ℕ) : (x \ y).card + (x ∩ y).card = x.card := by
    have d := card_sdiff_add_card_eq_card (inter_subset_left (s₁:=x) (s₂:=y))
    have e : x \ (x ∩ y) = x \ y := by
      ext t
      simp only [mem_sdiff,mem_inter]
      tauto
    rwa [e] at d
  have e := h p q
  have f := h q p
  rw [inter_comm q p] at f
  omega

theorem projected_variation (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (ha : 1 ≤ a) (fit : a+n < k) :
    let A := Travel.sample L k t
    let C := Travel.sample L k u
    changes C a n + unit (C a) + unit (A (a+n)) +
        2*(downs A a n \ downs C a n).card ≤
      changes A a n + unit (A a) + unit (C (a+n)) + 2*(keys L k t u a n).card := by
  have p := projected law hk ht le ha fit
  have z := balance (downs (Travel.sample L k u) a n) (downs (Travel.sample L k t) a n)
  have x := count_down (Travel.sample L k u) a n
  have y := count_down (Travel.sample L k t) a n
  dsimp only
  omega

theorem projected_bound (law : IsPSet L) (hk : 5 ≤ k)
    (ht : 1 ≤ t) (le : t ≤ horizon k) (ha : 1 ≤ a) (fit : a+n < k) :
    Ends.edges (Ends.atHeap L k) a (a+n) ≤ 2*(downs (Travel.sample L k t) a n).card +
      2*(keys L k t (horizon k) a n).card + 1 := by
  rw [Powers.actualCount law hk ha]
  change changes (Travel.sample L k (horizon k)) a n ≤ _
  have h := projected_variation law hk ht le ha fit
  have x := count_down (Travel.sample L k t) a n
  have b : unit (Travel.sample L k (horizon k) (a+n)) ≤ 1 := by
    unfold BCert.Second.Gap.unit
    split <;> omega
  dsimp only at h
  omega

#print axioms count_down
#print axioms apart
#print axioms inject
#print axioms projected
#print axioms projected_variation
#print axioms projected_bound

end BCert.Row12.Falling
