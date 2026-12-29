import RowEarlier
import WarmGame

/-!
The previously certified triangle covers all columns between twice
the row index and the proved onset on odd rows through 13. The next
odd row follows by the synchronized step alone.
-/
namespace BCert.Row12.Early

variable {L : Set Pos} {i j x y : ℕ}

private def oddEntry (i j : ℕ) : Bool :=
  decide ((BCert.Warm.bit (2*i) (2*j) = true ↔ j%2=1) ∧
    (BCert.Warm.bit (2*i+1) (2*j+1) = true ↔ j%2=1) ∧
    ¬BCert.Warm.bit (2*i) (2*j+1) = true)

private def shortRow (i : ℕ) : Bool :=
  decide (onset i ≤ 110) &&
    BCert.Warm.scan (fun n => oddEntry i (2*i+n)) (onset i - 2*i)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem shortRows :
    BCert.Warm.scan (fun r => shortRow (2*r+1)) 7 = true := by decide +kernel

private theorem entry (law : IsPSet L) (px : 0<x) (py : 0<y)
    (small : x≤28) (bound : y≤220) :
    P L x y ↔ BCert.Warm.bit x y = true :=
  (Warm.nonzero L px py).symm.trans
    (BCert.Warm.exactBit (Warm.laws law) x y (by omega) bound (.inl small))

/-- Full odd phase, including the first column at twice the row. -/
theorem shortOdd (law : IsPSet L) (hi : i≤13) (oi : i%2=1) (hj : 2*i≤j) :
    Phase L i j := by
  by_cases ready : onset i ≤ j
  · exact settled law (by omega) ready
  have test : shortRow i = true := by
    have h := BCert.Warm.scan_at shortRows (by omega : i/2 < 7)
    rwa [show 2*(i/2)+1=i by omega] at h
  obtain ⟨size,ok⟩ := Bool.and_eq_true _ _ |>.mp test
  have limit : onset i ≤ 110 := of_decide_eq_true size
  have q := BCert.Warm.scan_at ok (by omega : j-2*i < onset i - 2*i)
  rw [Nat.add_sub_of_le hj] at q
  rw [Phase,if_pos oi,E,D,H,
    entry law (by omega) (by omega) (by omega) (by omega),
    entry law (by omega) (by omega) (by omega) (by omega),
    entry law (by omega) (by omega) (by omega) (by omega)]
  exact of_decide_eq_true q

theorem seed7 (law : IsPSet L) : ∀ t ≥ 28, Phase L 7 t :=
  fun _ h => shortOdd law (by decide) (by decide) (by omega)

theorem seed9 (law : IsPSet L) : ∀ t ≥ 36, Phase L 9 t :=
  fun _ h => shortOdd law (by decide) (by decide) (by omega)

theorem seed11 (law : IsPSet L) : ∀ t ≥ 66, Phase L 11 t :=
  fun _ h => shortOdd law (by decide) (by decide) (by omega)

theorem seed13 (law : IsPSet L) : ∀ t ≥ 78, Phase L 13 t :=
  fun _ h => shortOdd law (by decide) (by decide) (by omega)

theorem seed15 (law : IsPSet L) : ∀ t ≥ 90, Phase L 15 t := by
  have r14 : ∀ t ≥ 30, Phase L 14 t :=
    fun _ ht => even_step (rules law) (by decide : 2≤14) (by decide)
      (by decide : 2*14 < 29)
      (fun _ h => shortOdd law (by decide) (by decide) (by omega)) ht
  exact Sync.enabled (m:=15) (b:=6) (rules law) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun _ ht => r14 _ (by omega))

#print axioms shortOdd
#print axioms seed7
#print axioms seed9
#print axioms seed11
#print axioms seed13
#print axioms seed15
end BCert.Row12.Early
