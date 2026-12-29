import DropNet

/-!
Only a restricted simultaneous rise can need two units. A backward
bit determines whether a run of northern ones can reach a relevant
projected triple. The bit depends entirely on the preceding row.
-/
namespace BCert.Second.Falling
open Gap
variable {p : Field} {i y : Nat}

/-- A three-one projection whose ordinary entries all vanish.
The northern run ends at the centre or one site to its left. -/
def trap (p : Field) (i y : Nat) :=
  odd p i y ∧ Z p (i-1) y ∧ odd p i (y+2) ∧
  ¬p.E (i-1) (y-1) ∧ ¬p.E (i-1) y ∧ ¬p.E (i-1) (y+1) ∧
  (¬Z p (i-1) (y-3) ∨ Z p (i-1) (y-2)) ∧
  (north p i y ∨ north p i (y-2)) ∧ ¬north p i (y+2)

/-- A new 01 with old 00 and both odd projections set has several
necessary conditions beyond the three-one projection itself. -/
theorem trapped (l : Laws p) (d : DLaw p) (hi : 4 ≤ i)
    (b : Band i y) (b' : Band i (y+2)) (sm : seam p i y)
    (gate : ((y-2)/i)%2=1) (off : ¬out p i y) (on : out p i (y+2))
    (a : ¬old p i y) (u : ¬old p i (y+2))
    (s : odd p i y) (t : odd p i (y+2)) : trap p i y := by
  have := b.room
  have right : Z p (i-1) (y+1) := by
    unfold odd at t
    rwa [show y+2-1=y+1 by omega] at t
  have high : Z p (i-1) y :=
    Classical.byContradiction (fun h => u (Gap.exit l b b' off on s h right))
  have center := (triple l d b sm s high right).2
  have block : north p i y ∨ north p i (y-2) := by
    apply Classical.byContradiction
    intro low
    exact u (oddExit l d b b' hi sm off on (fun n => low (.inl n))
      (fun n => low (.inr n)) s right)
  have east : p.E i (y+1) := by
    apply Classical.byContradiction
    intro no
    have v := clearLag l b b' off on no
    have west : ¬p.E i (y+2-1) := by rwa [show y+2-1=y+1 by omega]
    have m := unmix l (by omega : 2 ≤ i) (by omega : i<y+2-1) t
    exact ((outRule l b').mp on).2.2 ((l.e (by omega) (by omega)).mpr ⟨v,west,u,m⟩)
  have west : p.E i (y-1) := by
    apply Classical.byContradiction
    intro no
    have m := unmix l (by omega : 2 ≤ i) (by omega : i<y-1) s
    exact ((l.e (by omega) (by omega)).mp east).2.1
      ((l.e (by omega) (by omega)).mpr ⟨center,no,a,m⟩)
  have lw := (l.e (by omega) (by omega)).mp west
  refine ⟨s,high,t,lw.1,center,((l.e (by omega) (by omega)).mp east).1,
    ?_,block,((outRule l b').mp on).1⟩
  by_cases left : Z p (i-1) (y-3)
  · right
    apply Classical.byContradiction
    intro low
    have m := unmix l (by omega : 2 ≤ i) (by omega : i<y-3) left
    rw [show y-1-1=y-2 by omega] at lw
    rw [show y-3=y-2-1 by omega] at m
    exact lw.2.2.2 ((l.h (by omega) (by omega)).mpr
      ⟨gate,fun z => low (.inl z),fun z => low (.inr z),m,lw.2.1⟩)
  exact .inl left

def reserve (p : Field) (i y : Nat) (q : Prop) :=
  ¬old p i y ∧ odd p i y ∧ (out p i y ∨ ((north p i y ∨ north p i (y-2)) ∧ q))

def collision (p : Field) (i y : Nat) :=
  ¬north p i y ∧ north p i (y+2) ∧ ¬odd p i y ∧ odd p i (y+2)

noncomputable section

def charge (p : Field) (i y : Nat) (after : Prop) :=
  unit (signal p i y) + unit (collision p i y ∧ after)

private theorem transition (c v a u b n w s t q z : Prop)
    (ban : c → ¬b)
    (pull : c → ¬v → ¬n → ¬u ∧ (¬s → t))
    (hit : ¬c → v → ¬a → ¬u → s → t → (b ∨ w) ∧ q)
    (send : b → s → t → z → q) :
    unit (c ∧ ¬v) + unit (¬u ∧ t ∧ (v ∨ ((n ∨ b) ∧ z))) ≤
    unit (a ∧ ¬u) + unit (¬a ∧ s ∧ (c ∨ ((b ∨ w) ∧ q))) +
      (unit ((¬b ∧ n) ∨ (¬s ∧ t)) + unit ((¬b ∧ n ∧ ¬s ∧ t) ∧ z)) := by
  unfold unit
  grind

/-- A backward bit need only propagate through northern ones with
both odd projection bits present. Its values can be chosen separately
for every spatial interval. -/
theorem route (l : Laws p) (d : DLaw p) (hi : 4 ≤ i)
    (b : Band i y) (b' : Band i (y+2)) (sm : seam p i y)
    (gate : ((y-2)/i)%2=1) {q z : Prop} (hit : trap p i y → q)
    (send : north p i y → odd p i y → odd p i (y+2) → z → q) :
    unit (out p i y ∧ ¬out p i (y+2)) + unit (reserve p i (y+2) z) ≤
    unit (old p i y ∧ ¬old p i (y+2)) + unit (reserve p i y q) + charge p i y z := by
  have := b.room
  have pull (on : out p i y) (off : ¬out p i (y+2)) (n : ¬north p i (y+2)) :
      ¬old p i (y+2) ∧ (¬odd p i y → odd p i (y+2)) := by
    have m : p.E i (y+2) := by
      apply Classical.byContradiction
      intro no
      apply off
      refine (outRule l b').mpr ⟨n,?_,no⟩
      rw [show y+2+i-1=y+i+1 by omega]
      exact fun g => ((l.e (by omega) (by omega)).mp g).2.1 on
    refine ⟨(enter l b' m).1,?_⟩
    intro s
    apply Classical.byContradiction
    intro t
    have free : ¬signal p i y := fun e => e.elim (fun a => n a.2) (fun a => t a.2)
    exact s (force l d hi b b' on off free).2.1
  unfold reserve charge collision signal
  rw [Nat.add_sub_cancel]
  refine transition _ _ _ _ _ _ _ _ _ _ _ (fun u => ((outRule l b).mp u).1) pull ?_ send
  intro c v a u s t
  have h := trapped l d hi b b' sm gate c v a u s t
  exact ⟨h.2.2.2.2.2.2.2.1,hit h⟩

theorem reserve_le (p : Field) (i y : Nat) (q : Prop) :
    unit (reserve p i y q) ≤ unit (hold p i y) := by
  unfold reserve hold unit
  grind

theorem saving (p : Field) (i y : Nat) (z : Prop) :
    charge p i y z + unit (collision p i y ∧ ¬z) = toll p i y := by
  unfold charge collision signal toll unit
  grind

#print axioms trapped
#print axioms route
#print axioms reserve_le
#print axioms saving
end
end BCert.Second.Falling
