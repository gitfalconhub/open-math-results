import DropStates
import DropVisible

/-!
An upper envelope using only the ordinary and mixed projections of
row 2k-1. The old and new samples of row 2k occur in the proof but
never in the three tests. Reading one starts with both signs possible
apart from ordinary northern obstructions. At each subsequent reading
the tests for one and zero propagate from west to east.
-/
namespace BCert.Row12.Falling
open BCert.Row12.Warm Travel Crossing
open BCert.Second (Field)
open BCert.Second.Gap (out old north odd)
open BCert.Second.Falling (upper lower upper_ok lower_ok activate activates right_high)
variable {L : Set Pos} {k j r t : ℕ}

structure Caps where
  one : ℕ → Prop
  zero : ℕ → Prop
  drop : ℕ → Prop

def seedCaps (p : Field) (k : ℕ) : Caps where
  one r := ¬p.E (2*k-1) (slot k 1 r)
  zero _ := True
  drop r := ¬p.E (2*k-1) (slot k 1 r)

/-- At r=0 either value is allowed. -/
def canOne (p : Field) (k j : ℕ) (a : Caps) : ℕ → Prop
  | 0 => True
  | r+1 => upper p (2*k) (mid k j (r+1)) (a.one (r+1)) (canOne p k j a r)

def canZero (p : Field) (k j : ℕ) (a : Caps) : ℕ → Prop
  | 0 => True
  | r+1 => lower p (2*k) (mid k j (r+1)) (a.zero (r+1)) (canZero p k j a r)

/-- The right half of the new-drop test, and of the persistence test. -/
def rightOnce (p : Field) (i y : ℕ) :=
  north p i (y+2) ∨ (¬p.E (i-1) (y+2) ∧
    (¬BCert.Second.Z p (i-1) y ∨ (odd p i (y+2) ∧ ¬p.E (i-1) (y-i+1))))

def rightStay (p : Field) (i y : ℕ) :=
  north p i (y+2) ∨ (¬p.E (i-1) (y+2) ∧ ¬BCert.Second.Z p (i-1) y)

def canDrop (p : Field) (k j : ℕ) (a : Caps) (r : ℕ) :=
  let y := mid k j r
  let i := 2*k
  canOne p k j a r ∧ canZero p k j a (r+1) ∧ rightOnce p i y ∧
    ((a.one r ∧ ((a.drop r ∧ rightStay p i y) ∨ (north p i (y+2) ∧ a.one (r+1)))) ∨
     (a.zero r ∧ activate p i y ∧ (north p i (y+2) ∨ a.zero (r+1))))

def nextCaps (p : Field) (k j : ℕ) (a : Caps) : Caps :=
  ⟨canOne p k j a,canZero p k j a,canDrop p k j a⟩

/-- Index s stands for the sample at time s+1. -/
def levels (p : Field) (k : ℕ) : ℕ → Caps
  | 0 => seedCaps p k
  | s+1 => nextCaps p k (s+1) (levels p k s)

def caps (L : Set Pos) (k t : ℕ) := levels (field L) k (t-1)

structure SoundCaps (k : ℕ) (a : Caps) (w : ℕ → Prop) : Prop where
  one : ∀ r, r<k → w r → a.one r
  zero : ∀ r, r<k → ¬w r → a.zero r
  drop : ∀ r, 1≤r → r+1<k → edge w r → a.drop r

theorem seed_sound (law : IsPSet L) (hk : 5 ≤ k) :
    SoundCaps k (seedCaps (field L) k) (Travel.sample L k 1) := by
  have f (r : ℕ) (on : Travel.sample L k 1 r) :
      ¬(field L).E (2*k-1) (slot k 1 r) := by
    have hi : 2*k < slot k 1 r := by unfold slot; omega
    change (field L).E (2*k) (slot k 1 r) at on
    exact (((secondLaws law).e (by omega) hi).mp on).1
  exact ⟨fun r _ => f r,fun _ _ _ => trivial,fun r _ _ h => f r h.1⟩

theorem signs_sound {a : Caps} (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (prior : SoundCaps k a (Travel.sample L k j)) (r : ℕ) (fit : r<k) :
    (Travel.sample L k (j+1) r → canOne (field L) k j a r) ∧
    (¬Travel.sample L k (j+1) r → canZero (field L) k j a r) := by
  induction r with
  | zero => exact ⟨fun _ => trivial,fun _ => trivial⟩
  | succ s ih =>
    obtain ⟨u,v⟩ := ih (by omega)
    have b := band_ok hk hj (by omega : 1 ≤ s+1) fit
    have g := left_gate (j:=j) (by omega : 1 ≤ s+1) fit
    have w : out (field L) (2*k) (mid k j (s+1)-2) = Travel.sample L k (j+1) s := by
      rw [step_mid,Nat.add_sub_cancel,out_eq]
    rw [canOne,canZero,←out_eq L k j]
    constructor
    · apply upper_ok (secondLaws law) b g
      · rw [old_eq]
        exact prior.one _ fit
      rw [w]
      exact u
    apply lower_ok (secondLaws law) b
    · rw [old_eq]
      exact prior.zero _ fit
    rw [w]
    exact v

theorem next_sound {a : Caps} (law : IsPSet L) (hk : 5 ≤ k) (hj : 1 ≤ j)
    (prior : SoundCaps k a (Travel.sample L k j)) :
    SoundCaps k (nextCaps (field L) k j a) (Travel.sample L k (j+1)) := by
  have signs := signs_sound law hk hj prior
  refine ⟨fun r fit => (signs r fit).1,fun r fit => (signs r fit).2,?_⟩
  intro r hr fit d
  obtain ⟨allow,stay⟩ := necessary law hk hj hr fit d
  refine ⟨(signs r (by omega)).1 d.1,(signs (r+1) fit).2 d.2,allow.2,?_⟩
  have b := band_ok hk hj hr (by omega : r < k)
  have b' := band_ok hk hj (by omega : 1≤r+1) fit
  rw [step_mid] at b'
  have h := d
  simp only [edge,←out_eq L k j,step_mid] at h
  have high (e : Travel.sample L k j (r+1)) :
      north (field L) (2*k) (mid k j r+2) := by
    rw [←old_eq L k j,step_mid] at e
    exact right_high (secondLaws law) b b' h.1 h.2 e
  by_cases on : Travel.sample L k j r
  · left
    refine ⟨prior.one r (by omega) on,?_⟩
    by_cases e : Travel.sample L k j (r+1)
    · exact .inr ⟨high e,prior.one _ fit e⟩
    exact .inl ⟨prior.drop r hr fit ⟨on,e⟩,(stay on).2⟩
  right
  refine ⟨prior.zero r (by omega) on,?_,?_⟩
  · rw [←old_eq L k j] at on
    exact activates (secondLaws law) b (left_gate hr (by omega)) h.1 on
  by_cases e : Travel.sample L k j (r+1)
  · exact .inl (high e)
  exact .inr (prior.zero _ fit e)

theorem caps_sound (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) :
    SoundCaps k (caps L k t) (Travel.sample L k t) := by
  induction ht with
  | refl => exact seed_sound law hk
  | @step u hu ih =>
    have eq : caps L k (u+1) = nextCaps (field L) k u (caps L k u) := by
      cases u with
      | zero => exact (Nat.not_succ_le_zero _ hu).elim
      | succ _ => rfl
    rw [eq]
    exact next_sound law hk hu ih

#print axioms seed_sound
#print axioms signs_sound
#print axioms next_sound
#print axioms caps_sound
end BCert.Row12.Falling
