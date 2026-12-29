import RunStep

/-!
For a pointwise enlargement of a finite binary word, count the new
one-runs and the gaps lost to mergers exactly. No game input is used.
-/
namespace BCert.Row12.Horizon
open Classical BCert.Window BCert.Window.Runs
noncomputable section
variable {v w : Word} {a n r e : Nat}

/-- Walking through consecutive ones of u from r reaches a one of v.
The site immediately after the u-run is included. -/
def touches (v u : Word) (e r : Nat) : Prop :=
  ∃ j, r ≤ j ∧ j ≤ e ∧ v j ∧ ∀ p, r ≤ p → p < j → u p

/-- An added site connected to an old one on the right. -/
def joined (v w : Word) (e r : Nat) := bit (¬v r ∧ touches v w e r)

/-- The initial site of a wholly new run, with no old one in it. -/
def novel (v w : Word) (e r : Nat) := bit (w r ∧ ¬touches v w e r)

/-- An old gap which is filled all the way to the next old one. -/
def mergedGap (v w : Word) (e r : Nat) :=
  bit (v r ∧ ¬v (r+1) ∧ touches v w e (r+1))

def novelRise (v w : Word) (e r : Nat) :=
  bit (¬w r ∧ w (r+1) ∧ ¬touches v w e (r+1))

theorem touchStep (room : r ≤ e) :
    touches v w e r ↔ v r ∨ (w r ∧ touches v w e (r+1)) := by
  constructor
  · rintro ⟨j,a,b,one,path⟩
    by_cases same : j=r
    · exact .inl (same ▸ one)
    exact .inr ⟨path _ (Nat.le_refl _) (by omega),j,by omega,b,one,fun p l h => path p (by omega) h⟩
  rintro (one|⟨now,j,a,b,one,path⟩)
  · exact ⟨r,(Nat.le_refl _),room,one,fun _ _ _ => by omega⟩
  refine ⟨j,by omega,b,one,?_⟩
  intro p l h
  by_cases same : p=r
  · exact same.symm ▸ now
  exact path _ (by omega) h

theorem runIdentityEdge (more : r < e) (up : v r → w r)
    (next : v (r+1) → w (r+1)) :
    rising w r + joined v w e r + mergedGap v w e r =
      rising v r + joined v w e (r+1) + novelRise v w e r := by
  have h := touchStep (v:=v) (w:=w) (r:=r) (by omega : r ≤ e)
  have t := touchStep (v:=v) (w:=w) (r:=r+1) (by omega : r+1 ≤ e)
  simp only [rising,joined,mergedGap,novelRise,bit,h,t]
  by_cases x : v r <;> by_cases y : w r <;> by_cases z : v (r+1) <;>
    by_cases u : w (r+1) <;> by_cases b : touches v w e (r+1+1) <;>
    simp_all

theorem runIdentitySum (room : a+n ≤ e) (up : ∀ r, a ≤ r → r ≤ a+n → v r → w r) :
    total (rising w) a n + joined v w e a + total (mergedGap v w e) a n =
      total (rising v) a n + joined v w e (a+n) + total (novelRise v w e) a n := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have prev := ih (by omega) (fun r lo hi => up r lo (by omega))
    have edge := runIdentityEdge (by omega : a+n < e) (up _ (by omega) (by omega))
      (up _ (by omega) (by omega))
    rw [total,total,total,total,show a+(n+1)=a+n+1 by omega]
    omega

theorem runIdentityLeft (room : a ≤ e) (up : v a → w a) :
    bit (w a) = bit (v a) + joined v w e a + novel v w e a := by
  have h := touchStep (v:=v) (w:=w) room
  by_cases x : v a <;> by_cases y : w a <;> by_cases z : touches v w e (a+1) <;>
    simp_all [joined,novel,bit]

/-- Signed identity on every interval. The right bit contributes a
credit for every new terminal one, even if the entire run is new. -/
theorem runIdentity (up : ∀ r, a ≤ r → r ≤ a+n → v r → w r) :
    changes w a n + bit (w (a+n) ∧ ¬v (a+n)) + joined v w (a+n) a +
        2*total (mergedGap v w (a+n)) a n =
      changes v a n + novel v w (a+n) a + 2*total (novelRise v w (a+n)) a n := by
  have sum := runIdentitySum (Nat.le_refl _) up
  have first := runIdentityLeft (by omega : a ≤ a+n) (up a (Nat.le_refl _) (by omega))
  have last : joined v w (a+n) (a+n)=0 := by
    have no : ¬(¬v (a+n) ∧ touches v w (a+n) (a+n)) := by
      rintro ⟨off,j,lo,hi,on,_⟩
      exact off ((show j=a+n by omega) ▸ on)
    exact if_neg no
  have right : bit (w (a+n)) = bit (v (a+n)) + bit (w (a+n) ∧ ¬v (a+n)) := by
    have u := up (a+n) (by omega) (Nat.le_refl _)
    by_cases x : v (a+n) <;> by_cases y : w (a+n) <;> simp_all [bit]
  have leftCount := count_eq v a n
  have rightCount := count_eq w a n
  unfold runCount at leftCount rightCount
  omega

end
end BCert.Row12.Horizon
open BCert.Row12.Horizon
#print axioms touchStep
#print axioms runIdentityEdge
#print axioms runIdentitySum
#print axioms runIdentityLeft
#print axioms runIdentity
