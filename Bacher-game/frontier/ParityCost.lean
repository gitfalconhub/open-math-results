import Precursor
import Windows

/-!
A stride-two estimate across arbitrary physical columns. The local
test works even at a change of quotient or parity of the quotient.
-/
namespace BCert.Second
open Classical
noncomputable section

def closed (p : Field) (i j : Nat) := p.E i (j-i) ∨ p.E (i-1) j

def signal (p : Field) (i j : Nat) :=
  ((j-1)/i)%2=1 ∧ ¬Z p (i-1) (j-1)

variable {p : Field} {i j : Nat}

/-- With both sources constant, a change can occur in only one
direction. The signal specifies which value is left behind. -/
theorem direction (l : Laws p) (d : DLaw p) (hi : 4≤i) (hj : 2*i≤j)
    (chg : ¬(p.E i j ↔ p.E i (j+2)))
    (c : closed p i j ↔ closed p i (j+2))
    (s : signal p i j ↔ signal p i (j+2)) :
    ¬closed p i j ∧ (signal p i j ↔ p.E i j) := by
  have free (r : Nat) (hr : i<r) (y : p.E i r) : ¬closed p i r :=
    fun h => h.elim ((l.e (by omega) hr).mp y).2.2.1 ((l.e (by omega) hr).mp y).1
  have no : ¬closed p i j := fun v => chg (iff_of_false
    (fun g => free _ (by omega) g v) (fun g => free _ (by omega) g (c.mp v)))
  refine ⟨no,?_,?_⟩
  · intro sig
    have next := s.mp sig
    have z := zTriple d (by omega : 3≤i-1) (by omega : 2*(i-1)+2≤j+1)
    rw [show j+1-2=j-1 by omega,Nat.add_sub_cancel] at z
    have mid := (z.resolve_left sig.2).resolve_right next.2
    have nh : ¬p.H i j := by
      intro h
      have b := (l.h (by omega) (by omega)).mp h
      exact mid.elim b.2.1 b.2.2.1
    have off : ¬p.E i (j+2) := by
      intro y
      obtain ⟨_,west,_,mix⟩ := (l.e (by omega) (by omega)).mp y
      exact mix ((l.h (by omega) (by omega)).mpr
        ⟨next.1,fun h => next.2 (.inl h),fun h => next.2 (.inr h),nh,west⟩)
    exact Classical.byContradiction fun h => chg (iff_of_false h off)
  intro y
  apply Classical.byContradiction
  intro neg
  have no' : ¬closed p i (j+2) := fun h => no (c.mpr h)
  refine chg (iff_of_true y ((l.e (by omega) (by omega)).mpr
    ⟨fun h => no' (.inr h), ?_, fun h => no' (.inl h), ?_⟩))
  · intro x
    exact ((l.e (by omega) (by omega)).mp x).2.1 y
  intro x
  obtain ⟨g,u,v,_⟩ := (l.h (by omega) (by omega)).mp x
  exact neg (s.mpr ⟨g,fun h => h.elim u v⟩)

def bit (p : Prop) : Nat := if p then 1 else 0
def diff (p q : Prop) : Nat := if p ↔ q then 0 else 1
def phase (y c s : Prop) : Nat := (bit y + bit c + bit s)%2

theorem phase_le (y c s : Prop) : phase y c s ≤ 1 := by
  unfold phase
  omega

set_option maxHeartbeats 800000 in
theorem binary {y z c b s t : Prop}
    (dir : ¬(y ↔ z) → (c ↔ b) → (s ↔ t) → ¬c ∧ (s ↔ y)) :
    diff c b + diff s t + phase z b t = diff y z + phase y c s ∨
    diff c b + diff s t + phase z b t = diff y z + phase y c s + 2 := by
  by_cases h1 : y <;> by_cases h2 : z <;> by_cases h3 : c <;>
    by_cases h4 : b <;> by_cases h5 : s <;> by_cases h6 : t <;>
    simp_all [bit,diff,phase]

theorem union_le (x y u v : Prop) :
    diff (x ∨ u) (y ∨ v) ≤ diff x y + diff u v := by
  by_cases a : x <;> by_cases b : y <;> by_cases c : u <;>
    by_cases d : v <;> simp [diff,a,b,c,d]

#print axioms direction
#print axioms binary
#print axioms union_le

end
end BCert.Second
