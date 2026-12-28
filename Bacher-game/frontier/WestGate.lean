import Selector

/-!
Above the first two quotient strips the ordinary game can be
evaluated without the mixed state of the current row. The west
predecessor moves back either one column or two. In the latter
case the intervening cell cannot be used.
-/
namespace BCert.Second.Trace
open Classical
noncomputable section

def reset (p : Field) (i j : Nat) :=
  p.E (i-1) j ∨ (openH p i (j-1) ∧ ¬openH p i (j-2))

def prev (p : Field) (i j : Nat) :=
  if openH p i (j-1) then j-2 else j-1

def clear (p : Field) (i j : Nat) :=
  ¬reset p i j ∧ reset p i (prev p i j)

variable {p : Field} {i j : Nat}

theorem gate (l : Laws p) (hi : 2 ≤ i) (hj : i<j) :
    p.H i j ↔ openH p i j ∧ ¬p.H i (j-1) ∧ ¬p.E i j := by
  rw [l.h hi hj]
  constructor
  · rintro ⟨q,a,b,w,e⟩
    exact ⟨⟨q,fun h => h.elim a b⟩,w,e⟩
  rintro ⟨⟨q,r⟩,w,e⟩
  exact ⟨q,fun h => r (.inl h),fun h => r (.inr h),w,e⟩

theorem stop (l : Laws p) (hi : 2≤i) (hj : i+2<j)
    (kill : reset p i j) : ¬p.E i j := by
  intro e
  obtain ⟨north,west,_,mix⟩ := (l.e hi (by omega)).mp e
  obtain ⟨b,c⟩ := kill.resolve_left north
  apply mix
  apply (gate l hi (by omega)).mpr
  exact ⟨b,fun h => c ((gate l hi (by omega)).mp h).1,west⟩

theorem double_gate (l : Laws p) (d : DLaw p) (hi : 4≤i) (hj : 2*i+1 ≤ j)
    (a : openH p i (j-1)) (b : openH p i (j-2)) :
    p.H i (j-2) ↔ ¬p.E i (j-2) := by
  have z := zTriple d (by omega : 3 ≤ i-1) (by omega : 2*(i-1)+2 ≤ j-1)
  have u : Z p (i-1) (j-3) :=
    z.resolve_right (fun h => h.elim b.2 a.2)
  have w : ¬p.H i (j-2-1) := fun h =>
    ((gate l (by omega) (by omega)).mp h).1.2 u
  rw [gate l (by omega) (by omega)]
  exact ⟨fun h => h.2.2,fun v => ⟨b,w,v⟩⟩

/-- Exact NOR recurrence with two possible predecessors. -/
theorem one_bit (l : Laws p) (d : DLaw p) (hi : 4≤i) (hj : 2*i+1 ≤ j) :
    p.E i j ↔ ¬reset p i j ∧ ¬p.E i (prev p i j) ∧ ¬p.E i (j-i) := by
  have lg : 2 ≤ i := by omega
  have odd := gate (j:=j-1) l lg (by omega)
  have eq := l.e (j:=j) lg (by omega)
  unfold prev
  split
  · rename_i a
    by_cases b : openH p i (j-2)
    · have q := double_gate l d hi hj a b
      constructor
      · intro e
        obtain ⟨_,w,x,h⟩ := eq.mp e
        exact ⟨fun z => stop l lg (by omega) z e,fun y =>
          h (odd.mpr ⟨a,fun u => q.mp u y,w⟩),x⟩
      · rintro ⟨hn,ny,nx⟩
        have h := q.mpr ny
        exact eq.mpr ⟨fun y => hn (.inl y),fun y =>
          ((l.e lg (by omega)).mp y).2.2.2 h,nx,fun y => (odd.mp y).2.1 h⟩
    · have z : reset p i j := .inr ⟨a,b⟩
      exact iff_of_false (stop l lg (by omega) z) (fun h => h.1 z)
  · rename_i a
    constructor
    · intro e
      exact ⟨fun z => stop l lg (by omega) z e,(eq.mp e).2.1,(eq.mp e).2.2.1⟩
    · rintro ⟨hn,ny,nx⟩
      exact eq.mpr ⟨fun y => hn (.inl y),ny,nx,fun y => a (odd.mp y).1⟩

theorem free (l : Laws p) (d : DLaw p) (hi : 4≤i) (hj : 2*i+1 ≤ j)
    (off : clear p i j) : p.E i j ↔ ¬p.E i (j-i) := by
  have b : i+2 < prev p i j := by unfold prev;split <;> omega
  have n := stop l (by omega) b off.2
  rw [one_bit l d hi hj]
  exact ⟨fun h => h.2.2,fun y => ⟨off.1,n,y⟩⟩

#print axioms stop
#print axioms double_gate
#print axioms one_bit
#print axioms free
end
end BCert.Second.Trace
