import RunDiscount

/-!
An exact binary comparison problem. The upper word supplies entire
one-runs. After such a run the next site may also be set. The guard
restricts starts, except at the left endpoint. It may depend on the
earlier words. The relaxation ignores further game equations.
-/
namespace BCert.Row12.Horizon
open Classical BCert.Window BCert.Window.Runs
noncomputable section
variable {v w u g t : Word} {a n r e m : Nat}

/-- A choice of whole upper runs. -/
structure Choice (u g t : Word) (a e : Nat) : Prop where
  lit : ∀ r, a ≤ r → r ≤ e → t r → u r
  keep : ∀ r, a ≤ r → r < e → t r → u (r+1) → t (r+1)
  start : ∀ r, a ≤ r → r < e → ¬t r → t (r+1) → ¬u r ∧ g r

/-- Besides the chosen runs and the old lower ones, permit a one-site
extension to the right of a chosen run. -/
structure Overlay (v u g t w : Word) (a e : Nat) : Prop extends Choice u g t a e where
  includeOld : ∀ r, a ≤ r → r ≤ e → v r → w r
  includeNew : ∀ r, a ≤ r → r ≤ e → t r → w r
  head : w a → v a ∨ t a
  step : ∀ r, a ≤ r → r < e → w (r+1) → v (r+1) ∨ t (r+1) ∨ t r

def price (v u g : Word) (a n : Nat) :=
  changes v a n + novel v u (a+n) a + 2*total (retainRise v u g (a+n)) a n

theorem Overlay.follow (p : Overlay v u g t w a e)
    (lo : a ≤ r) (on : t r) (hit : touches v u e r) :
    touches v w e r := by
  obtain ⟨j,x,y,b,path⟩ := hit
  refine ⟨j,x,y,b,?_⟩
  have prior : ∀ z, r ≤ z → z < j → t z := by
    intro z
    induction z with
    | zero =>
      intro low _
      exact (show r=0 by omega) ▸ on
    | succ z ih =>
      intro low high
      by_cases eq : r=z+1
      · exact eq ▸ on
      exact p.keep z (by omega) (by omega) (ih (by omega) (by omega)) (path _ low high)
  exact fun z l h => p.includeNew z (by omega) (by omega) (prior z l h)

theorem Overlay.bill (p : Overlay v u g t w a (a+n)) :
    changes w a n + bit (w (a+n) ∧ ¬v (a+n)) + joined v w (a+n) a +
      2*total (mergedGap v w (a+n)) a n ≤ price v u g a n := by
  have first : novel v w (a+n) a ≤ novel v u (a+n) a := by
    unfold novel bit
    split
    · rename_i h
      have now := (p.head h.1).resolve_left (fun o => h.2 ((touchStep (by omega)).mpr (.inl o)))
      have good := p.lit a (Nat.le_refl _) (by omega) now
      rw [if_pos ⟨good,fun z => h.2 (p.follow (Nat.le_refl _) now z)⟩]
      exact Nat.le_refl _
    exact Nat.zero_le _
  have next : ∀ r, a ≤ r → r < a+n → 0 < novelRise v w (a+n) r →
      r < a+n ∧ ¬u r ∧ u (r+1) ∧ validRise v u g (a+n) r := by
    intro r lo hi pos
    have x : ¬w r ∧ w (r+1) ∧ ¬touches v w (a+n) (r+1) := by
      unfold novelRise bit at pos
      split at pos
      · assumption
      omega
    have old : ¬v (r+1) := fun b => x.2.2 ((touchStep hi).mpr (.inl b))
    have off : ¬t r := fun h => x.1 (p.includeNew _ lo (by omega) h)
    have on := ((p.step _ lo hi x.2.1).resolve_left old).resolve_right off
    obtain ⟨blank,can⟩ := p.start _ lo hi off on
    exact ⟨hi,blank,p.lit _ (by omega) hi on,can,
      fun h => x.1 (p.includeOld _ lo (by omega) h),fun h =>
        x.2.2 (p.follow (by omega) on h)⟩
  have add := budgetNovel (Nat.le_refl _) next
  rw [runIdentity p.includeOld]
  unfold price
  omega

#print axioms Overlay.follow
#print axioms Overlay.bill
end
end BCert.Row12.Horizon
