import RunOverlayChoice

/-! Sharpness of the two-word price under the run and guard rules.
The upper word is padded by zero at the right endpoint. -/
namespace BCert.Row12.Horizon
open Classical BCert.Window BCert.Window.Runs
noncomputable section
variable {v w u g t : Word} {a n r e m : Nat}

theorem chosenSum (room : a+n ≤ e) :
    total (rising (worst v u g a e)) a n =
      total (rising v) a n + total (retainRise v u g e) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := chosenRise (v:=v) (u:=u) (g:=g) (by omega : a ≤ a+n) (by omega : a+n < e)
    rw [total,total,total,ih (by omega),h]
    omega

theorem price_exact (v g : Word) (pad : ¬u (a+n)) :
    changes (worst v u g a (a+n)) a n = price v u g a n := by
  have e := count_eq (worst v u g a (a+n)) a n
  have d := count_eq v a n
  have h : bit (worst v u g a (a+n) a) =
      bit (v a) + novel v u (a+n) a := by
    have step := @touchStep v u a (a+n) (by omega)
    simp only [worst,chosenHead,novel,bit]
    split <;> split <;> split <;> first | rfl | omega | grind only
  have t : worst v u g a (a+n) (a+n) ↔ v (a+n) :=
    ⟨fun p => p.resolve_right (fun c => pad (chosenData c).1), Or.inl⟩
  unfold runCount at d e
  rw [h,t,chosenSum (Nat.le_refl _)] at e
  unfold price
  omega

theorem optimal (v g : Word) (pad : ¬u (a+n)) :
    (∀ t w, Overlay v u g t w a (a+n) → changes w a n ≤ price v u g a n) ∧
    ∃ t w, Overlay v u g t w a (a+n) ∧ changes w a n = price v u g a n := by
  refine ⟨?_,_,_,chosenOverlay v u g a (a+n),price_exact v g pad⟩
  intro t w ov
  have h := ov.bill
  omega

#print axioms chosenSum
#print axioms price_exact
#print axioms optimal
end
end BCert.Row12.Horizon
