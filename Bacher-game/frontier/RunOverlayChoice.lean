import RunOverlayPrice

/-! Choose precisely those upper runs that can add a disjoint one-run.
Never spill a site. The resulting binary word realizes the price. -/
namespace BCert.Row12.Horizon
open Classical BCert.Window BCert.Window.Runs
noncomputable section
variable {v w u g t : Word} {a n r e m : Nat}

/-- Selected sites, with the run start as a witness. -/
def chosen (v u g : Word) (a e : Nat) : Word := fun r =>
  ∃ s, a ≤ s ∧ s ≤ r ∧ ¬touches v u e s ∧
    (s=a ∨ (¬u (s-1) ∧ g (s-1) ∧ ¬v (s-1))) ∧
    ∀ j, s ≤ j → j ≤ r → u j

def worst (v u g : Word) (a e : Nat) : Word :=
  fun r => v r ∨ chosen v u g a e r

theorem chosenData (sel : chosen v u g a e r) :
    u r ∧ ¬touches v u e r := by
  obtain ⟨s,_,hi,off,_,path⟩ := sel
  refine ⟨path _ hi (Nat.le_refl _),?_⟩
  rintro ⟨j,lo,h,one,block⟩
  apply off
  refine ⟨j,by omega,h,one,?_⟩
  intro i b c
  by_cases l : i ≤ r
  · exact path _ b l
  exact block _ (by omega) c

theorem chosenHead :
    chosen v u g a e a ↔ u a ∧ ¬touches v u e a := by
  refine ⟨chosenData,fun p => ⟨a,Nat.le_refl _,Nat.le_refl _,p.2,.inl rfl,?_⟩⟩
  intro j l h
  exact (show a=j by omega) ▸ p.1

theorem chosenStep (lo : a ≤ r) :
    chosen v u g a e (r+1) ↔
      (chosen v u g a e r ∧ u (r+1)) ∨
      (¬u r ∧ u (r+1) ∧ validRise v u g e r) := by
  constructor
  · rintro ⟨s,h,k,none,b,path⟩
    by_cases last : s=r+1
    · subst s
      have c := b.resolve_left (by omega)
      rw [Nat.add_sub_cancel] at c
      exact .inr ⟨c.1,path _ k k,c.2.1,c.2.2,none⟩
    exact .inl ⟨⟨s,h,by omega,none,b,fun j x y => path j x (by omega)⟩,
      path _ k (Nat.le_refl _)⟩
  rintro (⟨⟨s,h,k,none,b,path⟩,w⟩|⟨off,on,g',p,q⟩)
  · refine ⟨s,h,by omega,none,b,?_⟩
    intro j x y
    by_cases old : j ≤ r
    · exact path _ x old
    exact (show r+1=j by omega) ▸ w
  refine ⟨r+1,by omega,Nat.le_refl _,q,.inr ?_,?_⟩
  · rw [Nat.add_sub_cancel]
    exact ⟨off,g',p⟩
  intro j x y
  exact (show r+1=j by omega) ▸ on

theorem chosenOverlay (v u g : Word) (a e : Nat) :
    Overlay v u g (chosen v u g a e) (worst v u g a e) a e := by
  refine ⟨⟨fun _ _ _ p => (chosenData p).1,?_,?_⟩,fun _ _ _ => Or.inl,
    fun _ _ _ => Or.inr,fun h => h,?_⟩
  · exact fun r lo _ h j => (chosenStep lo).mpr (.inl ⟨h,j⟩)
  · intro r lo _ off on
    have m := ((chosenStep lo).mp on).resolve_left (fun h => off h.1)
    exact ⟨m.1,m.2.2.1⟩
  intro r _ _ p
  exact p.imp_right Or.inl

theorem chosenRise (lo : a ≤ r) (hi : r < e) :
    rising (worst v u g a e) r = rising v r + retainRise v u g e r := by
  have now := @chosenData v u g a r e
  have next := @chosenData v u g a (r+1) e
  have b := @touchStep v u r e (by omega)
  have c := @touchStep v u (r+1) e hi
  have d := @chosenStep v u g a r e lo
  have simp : (¬worst v u g a e r ∧ worst v u g a e (r+1)) ↔
      (¬v r ∧ v (r+1)) ∨ (¬u r ∧ u (r+1) ∧ validRise v u g e r) := by
    unfold worst validRise at *
    grind only
  unfold rising retainRise bit
  rw [simp]
  split <;> split <;> split <;> first | rfl | omega | grind [validRise]

#print axioms chosenData
#print axioms chosenHead
#print axioms chosenStep
#print axioms chosenOverlay
#print axioms chosenRise
end
end BCert.Row12.Horizon
