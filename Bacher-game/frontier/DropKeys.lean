import DropJump

/-! Every new drop can use one of two neighboring sites in a
projection of the preceding physical row. The two-site windows
for distinct final drops are disjoint. -/
namespace BCert.Row12.Falling
open Travel BCert.Row12.Warm Early Progression BCert.Second
open BCert.Second.Gap (unit)
open scoped Classical
variable {L : Set Pos} {k j a n r s t u v x y : ℕ}

/-- Only Z and E of the preceding row enter the test. -/
def pulse (L : Set Pos) (k y : ℕ) :=
  Z (field L) (2*k-1) (y+1) ∧
    (¬Z (field L) (2*k-1) (y-1) ∨ Z (field L) (2*k-1) y)

def key (L : Set Pos) (k j v : ℕ) :=
  let y := mid k j v
  E L (2*k-1) y ∨
    (¬E L (2*k-1) (y+2*k) ∧ E L (2*k-1) (y+2*k+2)) ∨ pulse L k y

def seen (L : Set Pos) (k t u v : ℕ) :=
  ∃ j, t ≤ j ∧ j < u ∧ key L k j v

theorem from_mark (h : mark L k j r) : key L k j r := by
  rcases h with ⟨a,b⟩|⟨a,b⟩
  · right
    left
    rw [show mid k j r+2*k+2=mid k j r+2+2*k by omega]
    exact ⟨a,b⟩
  right
  right
  rw [pulse,show mid k j r+1=mid k j r+2-1 by omega]
  exact ⟨b,.inl a⟩

theorem from_extra (hr : 1 ≤ r) (h : extra L k j r) :
    key L k j r ∨ key L k j (r-1) := by
  have prev : mid k j (r-1)+2=mid k j r := by unfold mid;omega
  rcases h with e|x
  · exact .inl (.inl e)
  right
  right
  right
  rw [pulse,show mid k j (r-1)+1=mid k j r-1 by omega,
      show mid k j (r-1)-1=mid k j r-3 by omega,
      show mid k j (r-1)=mid k j r-2 by omega]
  rcases x with ⟨a,b⟩|⟨_,a,b⟩
  · exact ⟨b,.inl a⟩
  exact ⟨b,.inr a⟩

/-- The time chosen can always be the last creation of this drop. -/
theorem from_new (law : IsPSet L) (hk : 5 ≤ k) (ht : 1 ≤ t) (le : t ≤ u)
    (hr : 1 ≤ r) (fit : r+1<k)
    (h : edge (Travel.sample L k u) r) (old : ¬edge (Travel.sample L k t) r) :
    ∃ j v, t ≤ j ∧ j < u ∧ v ≤ r ∧ r ≤ v+1 ∧ key L k j v ∧
      ¬edge (Travel.sample L k j) r ∧
      ∀ b, j < b → b ≤ u → edge (Travel.sample L k b) r := by
  have single (b : ℕ) : repeated (Travel.sample L k b) r 1 ↔
      edge (Travel.sample L k b) r := by
    refine ⟨fun f => f 0 (by decide),?_⟩
    intro p l lb
    rwa [show l=0 by omega]
  rcases latest law hk ht le hr (by omega) ((single u).mpr h) with e|⟨j,l,b,q,d,w⟩
  · exact (old ((single t).mp (e t le_rfl le))).elim
  have z : key L k j r ∨ key L k j (r-1) := by
    rcases q with ⟨_,x⟩|⟨m,hm,x⟩
    · exact from_extra hr x
    rw [show m=0 by omega] at x
    exact .inl (from_mark x)
  have f : ¬edge (Travel.sample L k j) r := fun a => d ((single j).mpr a)
  have g (x : ℕ) (a : j < x) (c : x ≤ u) := (single x).mp (w x a c)
  rcases z with p|p
  · exact ⟨j,r,l,b,le_rfl,by omega,p,f,g⟩
  exact ⟨j,r-1,l,b,by omega,by omega,p,f,g⟩

#print axioms from_mark
#print axioms from_extra
#print axioms from_new

end BCert.Row12.Falling
