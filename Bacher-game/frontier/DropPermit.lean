import DropPair

/-!
Two different tests for one drop. The first permits a new drop.
The second is necessary if the drop is to survive from one even
reading to the next. A failure of the second can force an ordinary
one at the intervening odd site of the older reading.
-/
namespace BCert.Second.Falling
open Gap
variable {p : Field} {i y : Nat}

/-- A necessary upstream condition for a one immediately west
of the middle site. -/
def westDoor (p : Field) (i y : Nat) :=
  ¬p.E (i-1) (y-1) ∧ (¬Z p (i-1) (y-3) ∨ Z p (i-1) (y-2))

def entry (p : Field) (i y : Nat) :=
  ¬north p i y ∧ (¬north p i (y-2) ∨ westDoor p i y)

/-- Both tests use only row i-1. -/
def permit (p : Field) (i y : Nat) :=
  entry p i y ∧ (north p i (y+2) ∨ (¬p.E (i-1) (y+2) ∧
    (¬Z p (i-1) y ∨ (odd p i (y+2) ∧ ¬p.E (i-1) (y-i+1)))))

def persist (p : Field) (i y : Nat) :=
  entry p i y ∧ (north p i (y+2) ∨ (¬p.E (i-1) (y+2) ∧ ¬Z p (i-1) y))

theorem weaker (p : Field) (i y : Nat) (h : persist p i y) : permit p i y :=
  ⟨h.1,h.2.imp id (fun v => ⟨v.1,.inl v.2⟩)⟩

theorem door (l : Laws p) (b : Band i y) (gate : ((y-2)/i)%2=1)
    (h : p.E i (y-1)) : westDoor p i y := by
  have := b.row
  have := b.room
  have e := (l.e (by omega) (by omega)).mp h
  refine ⟨e.1,?_⟩
  by_cases left : Z p (i-1) (y-3)
  · right
    apply Classical.byContradiction
    intro low
    have m := unmix l (by omega : 2 ≤ i) (by omega : i<y-3) left
    rw [show y-1-1=y-2 by omega] at e
    rw [show y-3=y-2-1 by omega] at m
    exact e.2.2.2 ((l.h (by omega) (by omega)).mpr
      ⟨gate,fun z => low (.inl z),fun z => low (.inr z),m,e.2.1⟩)
  exact .inl left

theorem enter_test (l : Laws p) (b : Band i y) (gate : ((y-2)/i)%2=1)
    (on : out p i y) : entry p i y := by
  have := b.row
  have := b.room
  have v := (outRule l b).mp on
  refine ⟨v.1,?_⟩
  by_cases w : north p i (y-2)
  · right
    apply door l b gate
    apply Classical.byContradiction
    intro h
    apply v.2.1
    rw [l.e (by omega) (by omega),show y+i-1-i=y-1 by omega,
        show y+i-1-1=y-2+i by omega]
    have skip : ((y-2+i)/i)%2=0 := by
      rw [Nat.add_div_right _ (by omega)]
      omega
    refine ⟨?_,fun x => ((l.e (by omega) (by omega)).mp x).1 w,h,l.ban (by omega) skip⟩
    intro x
    have f := ((l.e (by omega) (by omega)).mp x).2.1
    rw [show y+i-1-1=y-2+i by omega] at f
    exact f w
  exact .inl w

theorem middle_one (l : Laws p) (b : Band i y) (b' : Band i (y+2))
    (on : out p i y) (off : ¬out p i (y+2)) (clear : ¬north p i (y+2)) :
    p.E i (y+2) := by
  have := b.row
  have := b.room
  apply Classical.byContradiction
  intro no
  apply off
  refine (outRule l b').mpr ⟨clear,?_,no⟩
  rw [show y+2+i-1=y+i+1 by omega]
  exact fun g => ((l.e (by omega) (by omega)).mp g).2.1 on

/-- Two consecutive projected ones rule out the ordinary right bit
in that row. The zero in the target row therefore needs its own lag. -/
theorem old_odd_one (l : Laws p) (d : DLaw p) (b : Band i y)
    (b' : Band i (y+2)) (on : out p i y) (e : p.E i (y+2)) (z : Z p (i-1) y) :
    odd p i (y+2) ∧ p.E i (y-i+1) := by
  have := b.row
  have := b.room
  have h := (l.e (by omega) (by omega)).mp e
  rw [show y+2-1=y+1 by omega] at h
  have east : odd p i (y+2) :=
    (enter l b' e).2.resolve_right (fun f => f (by rwa [Nat.add_sub_cancel]))
  have q : Z p (i-1) (y+1) := by
    unfold odd at east
    rwa [show y+2-1=y+1 by omega] at east
  have gap : ¬p.E (i-1) (y+1) := by
    intro u
    have w := ((l.e (by omega) (by omega)).mp u).2.2.2
    have f : ¬p.H (i-1) (y+1) := fun v => ((l.h (by omega) (by omega)).mp v).2.2.2.2 u
    exact pair d (m:=i-1) (t:=y+1) (by omega) (by omega) z q w f
  refine ⟨east,?_⟩
  apply Classical.byContradiction
  intro missed
  apply h.2.1
  rw [l.e (by omega) (by omega),show y+1-i=y-i+1 by omega]
  exact ⟨gap,((outRule l b).mp on).2.2,missed,unmix l (by omega) (by omega) z⟩

theorem permits (l : Laws p) (d : DLaw p) (b : Band i y)
    (b' : Band i (y+2)) (gate : ((y-2)/i)%2=1)
    (on : out p i y) (off : ¬out p i (y+2)) :
    permit p i y ∧ (old p i y → persist p i y) := by
  have := b.row
  have := b.room
  have left := enter_test l b gate on
  by_cases high : north p i (y+2)
  · exact ⟨⟨left,.inl high⟩,fun _ => ⟨left,.inl high⟩⟩
  have m := middle_one l b b' on off high
  have n := ((l.e (by omega) (by omega)).mp m).1
  by_cases z : Z p (i-1) y
  · obtain ⟨east,oddOne⟩ := old_odd_one l d b b' on m z
    have h := (l.e (by omega) (by omega)).mp oddOne
    exact ⟨⟨left,.inr ⟨n,.inr ⟨east,h.1⟩⟩⟩,fun a => (h.2.1 a).elim⟩
  exact ⟨⟨left,.inr ⟨n,.inl z⟩⟩,fun _ => ⟨left,.inr ⟨n,z⟩⟩⟩

/-- New drops use either a directed rise, an ordinary northern one
at the middle site, or the pulse immediately to the west. In the
last two cases the previous row has an ordinary zero at y-1. -/
theorem origin (l : Laws p) (d : DLaw p) (hi : 4 ≤ i)
    (b : Band i y) (b' : Band i (y+2)) (gate : ((y-2)/i)%2=1)
    (on : out p i y) (off : ¬out p i (y+2))
    (fresh : ¬(old p i y ∧ ¬old p i (y+2))) :
    signal p i y ∨ (odd p i y ∧ ¬p.E (i-1) (y-1) ∧
      (p.E (i-1) y ∨ westDoor p i y)) := by
  have := b.room
  by_cases sig : signal p i y
  · exact .inl sig
  obtain ⟨_,s,oldOff⟩ := force l d hi b b' on off sig
  have a : ¬old p i y := fun g => fresh ⟨g,oldOff⟩
  by_cases v : p.E (i-1) y
  · exact .inr ⟨s,((l.e (by omega) (by omega)).mp v).2.1,.inl v⟩
  have w : p.E i (y-1) := by
    apply Classical.byContradiction
    intro neg
    exact ((outRule l b).mp on).2.2 ((l.e (by omega) (by omega)).mpr
      ⟨v,neg,a,unmix l (by omega) (by omega) s⟩)
  have dw := door l b gate w
  exact .inr ⟨s,dw.1,.inr dw⟩

#print axioms enter_test
#print axioms old_odd_one
#print axioms permits
#print axioms origin
end BCert.Second.Falling
