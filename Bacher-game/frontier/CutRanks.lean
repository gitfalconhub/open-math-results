import Selector

/-!
Filter a row from left to right. The column j stores three cutoff
ranks. A rank at least b excludes its state even if the entire history
strictly before b is unspecified. A single pass describes all b.
-/
namespace BCert.Second
open BCert.Window
open Classical
noncomputable section
namespace Filter

structure Ranks where
  noE : Nat
  noH : Nat
  noZero : Nat

def Valid (b : Nat) (r : Ranks) (e h : Prop) :=
  (b ≤ r.noE → ¬e) ∧ (b ≤ r.noH → ¬h) ∧
    (b ≤ r.noZero → ¬e → ¬h → False)

def unknown : Ranks := ⟨0,0,0⟩
def yesE (u : Ranks) := min u.noH u.noZero
def resolved (u : Ranks) := max u.noE (yesE u)

def rest (P : Prop) (w x : Ranks) :=
  min w.noE (max w.noZero (if P then 0 else x.noE))

def update (P B : Prop) (j : Nat) (w x : Ranks) : Ranks :=
  let R := rest P w x
  ⟨min j (if P then j else max w.noZero (yesE x)),
   min j (if B then R else j),
   min j (min w.noH (if B then j else R))⟩

variable {P B E H we wh xe xh : Prop} {b j : Nat} {w x : Ranks}

theorem forcedE (v : Valid b x xe xh) (h : b ≤ yesE x) : xe := by
  have l := Nat.le_min.mp h
  exact Classical.byContradiction (fun n => v.2.2 l.2 n (v.2.1 l.1))

theorem result (v : Valid b x xe xh) (known : b ≤ resolved x) :
    xe ↔ b ≤ yesE x := by
  refine ⟨?_,forcedE v⟩
  intro e
  unfold resolved at known
  have bad : ¬ b ≤ x.noE := fun h => v.1 h e
  omega

theorem past (b : Nat) (hb : 1≤b) (e h : Prop) : Valid b unknown e h := by
  unfold Valid unknown
  exact ⟨fun a => False.elim ((Nat.not_lt_of_ge a) hb),
    fun a => False.elim ((Nat.not_lt_of_ge a) hb),
    fun a => False.elim ((Nat.not_lt_of_ge a) hb)⟩

/-- After a non-H west state, a missing ordinary E must come from a
west E or from a free west site blocked from above or by its lag. -/
theorem residual (hb : 1 ≤ b) (wv : Valid b w we wh) (xv : Valid b x xe xh)
    (e : E ↔ ¬P ∧ ¬we ∧ ¬xe ∧ ¬wh) (r : b ≤ rest P w x)
    (nw : ¬wh) : E := by
  obtain ⟨a,c⟩ := Nat.le_min.mp r
  have ne := wv.1 a
  have nt : ¬ b ≤ w.noZero := fun h => wv.2.2 h ne nw
  have u : b ≤ (if P then 0 else x.noE) := by omega
  split at u
  · omega
  rename_i off
  exact e.mpr ⟨off,ne,xv.1 u,nw⟩

theorem valid_update (hb : 1 ≤ b)
    (wv : Valid b w we wh) (xv : Valid b x xe xh)
    (e : b ≤ j → (E ↔ ¬P ∧ ¬we ∧ ¬xe ∧ ¬wh))
    (h : b ≤ j → (H ↔ B ∧ ¬wh ∧ ¬E)) :
    Valid b (update P B j w x) E H := by
  refine ⟨?_,?_,?_⟩
  · intro m y
    obtain ⟨a,c⟩ := Nat.le_min.mp m
    obtain ⟨u,v,z,q⟩ := (e a).mp y
    rw [if_neg u] at c
    have n : ¬ b ≤ w.noZero := fun t => wv.2.2 t v q
    exact z (forcedE xv (by omega))
  · intro m y
    obtain ⟨a,c⟩ := Nat.le_min.mp m
    obtain ⟨u,v,z⟩ := (h a).mp y
    rw [if_pos u] at c
    exact z (residual hb wv xv (e a) c v)
  intro m ny nz
  obtain ⟨a,c⟩ := Nat.le_min.mp m
  obtain ⟨u,v⟩ := Nat.le_min.mp c
  have west := wv.2.1 u
  by_cases gate : B
  · exact nz ((h a).mpr ⟨gate,west,ny⟩)
  rw [if_neg gate] at v
  exact ny (residual hb wv xv (e a) v west)

#print axioms forcedE
#print axioms result
#print axioms valid_update
end Filter
end
end BCert.Second
