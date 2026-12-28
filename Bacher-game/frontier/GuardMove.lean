import WestGate
import LastOdd

/-!
Persistence along columns y, y+m+1, ... in row m.
A failure after a true entry can be charged to row m-1.
The exact double-gate exception still uses one left entry of m.
-/
namespace BCert.Second.Trace
open Classical
noncomputable section

def shock (p : Field) (m x : Nat) :=
  p.E (m-1) x ∨ openH p m (x-1)

def saved (p : Field) (m x : Nat) :=
  openH p m (x-1) ∧ openH p m (x-2) ∧ ¬p.E m (x-2)

variable {p : Field} {x m y i t r T : Nat}

theorem held (l : Laws p) (hm : 2≤m) (hy : m<y) (loc : x=y+m+1)
    (on : p.E m y) : ¬p.E m (x-1) ∧ ¬p.E m (x-m) := by
  constructor
  · intro h
    have n := ((l.e hm (by omega)).mp h).2.2.1
    rw [show x-1-m=y by omega] at n
    exact n on
  intro h
  have n := ((l.e hm (by omega)).mp h).2.1
  rw [show x-m-1=y by omega] at n
  exact n on

theorem next_exact (l : Laws p) (d : DLaw p) (hm : 4≤m) (hy : m<y)
    (loc : x=y+m+1) (on : p.E m y) :
    p.E m x ↔ ¬p.E (m-1) x ∧ (¬openH p m (x-1) ∨ saved p m x) := by
  obtain ⟨w,z⟩ := held l (by omega) hy loc on
  rw [one_bit l d hm (by omega)]
  by_cases b : openH p m (x-1)
  · rw [show prev p m x=x-2 by simp [prev,b]]
    constructor
    · rintro ⟨n,u,_⟩
      exact ⟨fun h => n (.inl h),.inr ⟨b,
        Classical.byContradiction (fun no => n (.inr ⟨b,no⟩)),u⟩⟩
    rintro ⟨n,v⟩
    obtain ⟨_,a,w'⟩ := v.resolve_left (fun h => h b)
    exact ⟨fun h => ((h.resolve_left n).2 a),w',z⟩
  rw [show prev p m x=x-1 by simp [prev,b]]
  exact ⟨fun h => ⟨fun v => h.1 (.inl v),.inl b⟩,
    fun h => ⟨fun v => b (v.resolve_left h.1).1,w,z⟩⟩

theorem next_clean (l : Laws p) (hm : 2≤m) (hy : m<y)
    (loc : x=y+m+1) (on : p.E m y) (calm : ¬shock p m x) : p.E m x := by
  obtain ⟨w,z⟩ := held l hm hy loc on
  exact (l.e hm (by omega)).mpr ⟨fun f => calm (.inl f),w,z,
    fun f => calm (.inr ((gate l hm (by omega)).mp f).1)⟩

/-- Missing Z can be paid for by a D on one of two older sites. -/
theorem causes (d : DLaw p) (hm : 3≤m) (hx : 2*m≤x)
    (bad : shock p m x) :
    p.E (m-1) x ∨ ((x-1)/m)%2=1 ∧
      (p.D (m-2) (x-1) ∨ p.D (m-1) (x-2)) := by
  rcases bad with b|⟨g,w⟩
  · exact .inl b
  refine .inr ⟨g,?_⟩
  apply Classical.byContradiction
  intro ne
  apply w
  exact .inl ((d (by omega) (by omega)).mpr ⟨fun z => ne (.inl z),
    fun z => ne (.inr z),fun z => w (.inr z)⟩)

def lit (p : Field) (i t r : Nat) := p.E (i-1) (atX i t r - 1)

def later (p : Field) (i t T r : Nat) :=
  ∀ s, t<s → s≤T → ¬shock p (i-1) (atX i s r - 1)

theorem persists (l : Laws p) (hi : 4≤i) (hr : 1≤r) (ht : 2≤t)
    (start : lit p i t r) (safe : later p i t T r) :
    ∀ s, t≤s → s≤T → lit p i s r := by
  intro s hs
  induction hs with
  | refl => exact fun _ => start
  | @step s h ih =>
    intro endpt
    have big := high (i:=i) (Nat.le_trans ht h) hr
    apply next_clean l (m:=i-1) (y:=atX i s r-1) (by omega) (by omega)
      _ (ih (Nat.le_of_succ_le endpt)) (safe (s+1) (Nat.lt_succ_of_le h) endpt)
    unfold atX
    rw [Nat.mul_succ]
    omega

def spike (p : Field) (i t r : Nat) :=
  ¬Z p (i-1) (atX i t r - 1) ∧ Z p (i-1) (atX i t r - 2)

theorem reaches (l : Laws p) (hi : 4≤i) (hr : 1≤r) (ht : 2≤t)
    (le : t<T) (odd : t%2=1) (z : spike p i t r) (first : lit p i (t+1) r)
    (safe : later p i (t+1) T r) : LastOdd p i T r :=
  ⟨t,ht,le,odd,z.1,z.2,fun s lo up _ => persists l hi hr (by omega) first safe s lo up⟩

#print axioms next_exact
#print axioms next_clean
#print axioms causes
#print axioms persists
#print axioms reaches
end
end BCert.Second.Trace
