import CutHistory

/-!
All earlier inputs, including the earlier part of the previous row,
can be erased without affecting the test at a fixed cutoff.
-/
namespace BCert.Second.Filter
open BCert.Window
open Classical
noncomputable section

def Reads (b : Nat) (u v : Ranks) :=
  (b ≤ u.noE ↔ b ≤ v.noE) ∧
  (b ≤ u.noH ↔ b ≤ v.noH) ∧
  (b ≤ u.noZero ↔ b ≤ v.noZero)

def Same (p q : Field) (i b : Nat) :=
  ∀ j, b ≤ j → (p.E (i-1) j ↔ q.E (i-1) j) ∧ (Z p (i-1) j ↔ Z q (i-1) j)

variable {p q : Field} {b i j : Nat} {w w' x x' : Ranks}

private theorem le_larger {x y z : Nat} : x ≤ max y z ↔ x ≤ y ∨ x ≤ z := by omega

theorem read_yes (h : Reads b w w') :
    b ≤ yesE w ↔ b ≤ yesE w' := by
  simp only [yesE,Nat.le_min,h.2.1,h.2.2]

theorem read_resolved (h : Reads b w w') :
    b ≤ resolved w ↔ b ≤ resolved w' := by
  simp only [resolved,le_larger,read_yes h,h.1]

theorem read_update (P B : Prop) (hw : Reads b w w') (hx : Reads b x x') :
    Reads b (update P B j w x) (update P B j w' x') := by
  by_cases u : P <;> by_cases v : B <;>
    simp only [Reads,update,rest,u,v,if_true,if_false,yesE,Nat.le_min,le_larger,
      hw.1,hw.2.1,hw.2.2,hx.1,hx.2.1,hx.2.2,iff_self,and_self]

theorem before (P A Q B : Prop) (lt : j<b) :
    Reads b (update P A j w x) (update Q B j w' x') := by
  simp [Reads,update,Nat.le_min,Nat.not_le.mpr lt]

theorem local_clock (same : Same p q i b) (j : Nat) :
    Reads b (clock p i j) (clock q i j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    unfold clock
    split
    · rename_i h
      by_cases late : b ≤ j
      · obtain ⟨e,z⟩ := same j late
        have gate : openH p i j = openH q i j := by unfold openH;rw [z]
        rw [propext e,gate]
        exact read_update _ _ (ih (j-1) (by omega)) (ih (j-i) (by omega))
      exact before _ _ _ _ (by omega)
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem local_maximum (same : Same p q i b) (a n t : Nat) :
    maximum p i b t a n = maximum q i b t a n := by
  have f : known p i b t = known q i b t :=
    funext fun _ => propext (read_resolved (local_clock same _))
  have g : guess p i b t = guess q i b t :=
    funext fun _ => propext (read_yes (local_clock same _))
  rw [maximum,f,g,maximum]

/-- The necessary input is a finite slice only. -/
def erase (p : Field) (b stop : Nat) : Field :=
  ⟨fun i j => b ≤ j ∧ j ≤ stop ∧ p.E i j,
   fun i j => b ≤ j ∧ j ≤ stop ∧ p.H i j,
   fun i j => b ≤ j ∧ j ≤ stop ∧ p.D i j⟩

theorem bounded_clock (p : Field) (b i : Nat) {stop j : Nat} (up : j ≤ stop) :
    Reads b (clock p i j) (clock (erase p b stop) i j) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    unfold clock
    split
    · rename_i h
      by_cases late : b ≤ j
      · have a : (erase p b stop).E (i-1) j = p.E (i-1) j := by simp [erase,late,up]
        have c : openH (erase p b stop) i j = openH p i j := by
          simp [openH,erase,Z,late,up]
        rw [a,c]
        exact read_update _ _ (ih (j-1) (by omega) (by omega))
          (ih (j-i) (by omega) (by omega))
      exact before _ _ _ _ (by omega)
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

/-- This version reads nothing outside [b,it+2(a+n)] in row i-1. -/
def budget (p : Field) (i b t a n : Nat) :=
  maximum (erase p b (atX i t (a+n))) i b t a n

theorem clipped_bound (l : Laws p) (hi : 2≤i) (hb : 1≤b) (a n t : Nat) :
    changes (band p i t) a n ≤ budget p i b t a n := by
  apply ceiling_ge
  intro r _ hi' ok
  have read := bounded_clock p b i
    (by unfold atX;omega : atX i t r ≤ atX i t (a+n))
  have pin := (read_resolved read).mpr ok
  exact (result (valid_clock hb (ordinary l hi b) _) pin).trans (read_yes read)

#print axioms local_clock
#print axioms local_maximum
#print axioms bounded_clock
#print axioms clipped_bound
end
end BCert.Second.Filter
