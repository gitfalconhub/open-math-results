import GuardMove

/-!
A two-time update. The intermediate column is x and the later
column is x+i. The rule uses the old answer at this site or the
already updated answer immediately to the left.
-/
namespace BCert.Second.Trace

variable {p : Field} {i m x z : Nat}

def flank (p : Field) (m x : Nat) :=
  Z p (m-1) (x-2) ∧ ¬Z p (m-1) (x-1)

theorem flank_stop (l : Laws p) (hm : 2≤m) (hx : m+2<x)
    (b : ((x-1)/m)%2=1) (g : flank p m x) :
    ¬p.E m x ∧ ¬p.H m (x-2) := by
  have n : ¬openH p m (x-2) := fun u => u.2 g.1
  exact ⟨stop l hm hx (.inr ⟨⟨b,g.2⟩,n⟩),
    fun u => n ((gate l hm (by omega)).mp u).1⟩

theorem odd_shadow (l : Laws p) (d : DLaw p) (hm : 3≤m) (hz : 2*m+1<z)
    (on : p.D (m-1) (z-1)) : ¬Z p m (z-1) ∧ Z p m z := by
  have no : ¬p.D m (z-1) := fun u => ((d (by omega) (by omega)).mp u).1 on
  refine ⟨fun u => u.elim no (fun b => ((l.h (by omega) (by omega)).mp b).2.1 on),?_⟩
  apply Classical.byContradiction
  intro off
  exact off (.inl ((d (by omega) (by omega)).mpr
    ⟨fun u => ((d (by omega) (by omega)).mp u).2.1 on,no,fun u => off (.inr u)⟩))

def source (p : Field) (i x : Nat) :=
  ¬p.E i (x-1) ∧ ¬p.H i (x-1)

theorem source_of_D (l : Laws p) (d : DLaw p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x-2)/i)%2=1)
    (u : p.D (i-2) (x-4)) (v : p.D (i-2) (x-2)) : source p i x := by
  have a := odd_shadow (m:=i-1) (z:=x-3) l d (by omega) (by omega) u
  have c := odd_shadow (m:=i-1) (z:=x-1) l d (by omega) (by omega) v
  exact ⟨(flank_stop (x:=x-1) l (by omega) (by omega) b ⟨a.2,c.1⟩).1,
    fun h => ((gate l (by omega) (by omega)).mp h).1.2 c.2⟩

def bridge (p : Field) (i x : Nat) :=
  ¬p.E (i-1) (x+i) ∧ (p.E (i-1) x ∨ p.E (i-1) (x+i-1))

theorem bridge_of_flank (l : Laws p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/(i-1))%2=1) (c : ((x+i-3)/(i-1))%2=1)
    (f : flank p (i-1) (x+i)) (g : flank p (i-1) (x+i-2))
    (e : ¬p.E (i-2) (x+i-1)) : bridge p i x := by
  have a := flank_stop l (by omega) (by omega) b f
  have r := flank_stop (x:=x+i-2) l (by omega) (by omega) c g
  refine ⟨a.1,?_⟩
  by_cases on : p.E (i-1) x
  · exact .inl on
  right
  apply (l.e (by omega) (by omega)).mpr
  rw [show x+i-1-(i-1)=x by omega]
  exact ⟨e,r.1,on,a.2⟩

theorem two_step (l : Laws p) (hi : 6≤i) (hx : 2*i+4≤x)
    (b : ((x+i-1)/i)%2=0) (c : ((x+i-2)/i)%2=0)
    (start : source p i x) (finish : bridge p i x) :
    p.E i (x+i) ↔
      (p.E (i-1) x ∧ p.E i (x+i-2)) ∨ (¬p.E (i-1) x ∧ p.E i (x-i)) := by
  have odd : p.E i x ↔ ¬p.E (i-1) x ∧ ¬p.E i (x-i) := by
    rw [l.e (by omega) (by omega)]
    simp [start.1,start.2]
  have alt : p.E (i-1) (x+i-1) ↔ ¬p.E (i-1) x := by
    constructor
    · intro a
      have no := ((l.e (by omega) (by omega)).mp a).2.2.1
      rw [show x+i-1-(i-1)=x by omega] at no
      exact no
    exact fun no => finish.2.resolve_left no
  have mid : p.E i (x+i-1) ↔ p.E (i-1) x ∧ ¬p.E i (x+i-2) := by
    rw [l.e (by omega) (by omega),alt,show x+i-1-i=x-1 by omega,show x+i-1-1=x+i-2 by omega]
    simp [start.1,l.ban (by omega : 0<i) c]
  rw [l.e (by omega) (by omega),mid,Nat.add_sub_cancel,odd]
  by_cases a : p.E (i-1) x <;> simp [a,finish.1,l.ban (by omega : 0<i) b]

#print axioms flank_stop
#print axioms odd_shadow
#print axioms source_of_D
#print axioms bridge_of_flank
#print axioms two_step
end BCert.Second.Trace
