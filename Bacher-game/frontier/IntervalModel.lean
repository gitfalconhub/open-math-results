import IntervalExact

/-!
The interval formula defines a possible word at every time for an
arbitrary filling of the cut. The same update law holds for every
filling, even when it is not a possible ordinary-game history.
-/
namespace BCert.Second.Trace
open BCert.Window
open Classical
noncomputable section

def model (p : Field) (i : Nat) (c : Nat → Nat) (z : Word) (t r : Nat) :=
  stretch z (beginAt p i c r t) r

variable {p : Field} {i T r n : Nat} {c : Nat → Nat} {z : Word}

theorem initial_index (p : Field) (i : Nat) (c : Nat → Nat) (r : Nat) :
    beginAt p i c r (c r)=r := by
  cases r with
  | zero => rfl
  | succ r =>
    cases r with
    | zero => rfl
    | succ r =>
      rw [begin_next]
      have a := requested (p:=p) (i:=i) (r:=r+2) (b:=c (r+2)) (n:=c (r+2))
      rw [if_pos (a.resolve_right (fun h => (Nat.not_lt.mpr h.2.1) h.1))]

theorem init_model (p : Field) (i : Nat) (c : Nat → Nat) (z : Word) (r : Nat) :
    model p i c z (c r) r ↔ z r := by
  unfold model
  rw [initial_index]
  exact ⟨fun h => h r (Nat.le_refl _) (Nat.le_refl _),
    fun yes j lo hi => by rwa [show j=r by omega]⟩

theorem model_update (ok : Ready p i T c) (hr : 1≤r) (lo : c r ≤ n) (up : n<T) :
    model p i c z (n+1) r ↔ model p i c z n r ∧
      (wants p i r (n+1) → model p i c z (n+1) (r-1)) := by
  by_cases need : wants p i r (n+1)
  · have mid : r≠1 := by
      rintro rfl
      exact ok.2.2 _ (by omega) up need
    obtain ⟨j,eq⟩ : ∃ j, r=j+2 := ⟨r-2,by omega⟩
    subst r
    have h : beginAt p i c (j+2) (n+1) = beginAt p i c (j+1) (n+1) := by
      have u : request p i (j+2) (c (j+2)) (n+1)=n+1 := by
        rw [request,if_pos ⟨by omega,need⟩]
      rw [begin_next,u,if_neg (by omega : ¬n+1=0)]
    have h' := begin_time p i c (j+2) (Nat.le_succ n)
    have b := begin_bounds p i c (r:=j+2) (by omega) n
    rw [show j+2-1=j+1 by omega]
    constructor
    · intro yes
      exact ⟨fun x low high => yes x (Nat.le_trans h' low) high,
        fun _ x low high => yes x (by omega) (by omega)⟩
    rintro ⟨prev,left⟩ x low high
    by_cases endpt : x=j+2
    · rw [endpt]
      exact prev (j+2) b.2 (Nat.le_refl _)
    exact left need x (by omega) (by omega)
  have still : beginAt p i c r (n+1)=beginAt p i c r n := by
    cases r with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have u : request p i (j+2) (c (j+2)) (n+1)=request p i (j+2) (c (j+2)) n := by
          rw [request,if_neg (fun h => need h.2)]
        rw [begin_next,begin_next,u]
  simp [model,still,need]

#print axioms init_model
#print axioms model_update
end
end BCert.Second.Trace
