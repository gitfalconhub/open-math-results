import RelayLaws

namespace BCert.CrossLag
open Second
variable {p : Field} {b m i j : Nat}

/-- Three aligned first readings force an ordinary rise at the
    complementary smaller row whenever the next reading is zero. -/
theorem rise (w : Box p b m) (hi : m+4≤i) (lo : i+3<j)
    (near : j-i+4≤b) (ei : i%2=0) (ej : j%2=0)
    (old : ¬p.E (i-4) (j+1)) (mid : p.E (i-2) j) (last : p.E i j) :
    ¬p.E (j-i+2) (i-2) ∧ ¬p.E (j-i) i ∧ (p.E i (j+2) ↔ ¬p.E (j-i+2) i) := by
  have := w.size
  have := w.big
  have s := (w.e (by omega) (by omega)).mp mid
  have l := (w.e (by omega) (by omega)).mp last
  have z : ¬p.E (i-2) (j+1) := fun u =>
    ((w.e (by omega) (by omega)).mp u).2.1 mid
  have a : ¬p.H (i-1) (j-1) := by
    apply w.shadow (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show i-1-1=i-2 by omega]
    exact s.2.1
  have c : ¬p.H (i-1) (j+1) := by
    apply w.shadow (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show i-1-1=i-2 by omega]
    exact z
  have e : ¬p.H (i-3) (j+1) := by
    apply w.shadow (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show i-3-1=i-4 by omega]
    exact old
  have f := w.shut (by omega) (by omega) (by omega) mid
  have n : ¬p.D (i-1) j := by
    apply w.noD (by omega) (by omega) (by omega) _ a l.1
    rw [show i-1-1=i-2 by omega]
    exact f
  have q : ¬p.D (i-2) (j+1) := by
    apply w.noD (by omega) (by omega) (by omega) _ f z
    rw [show i-2-1=i-3 by omega]
    exact e
  have d : p.D (i-1) (j+1) := by
    apply (w.d (by omega) (by omega)).mpr
    rw [show i-1-1=i-2 by omega]
    exact ⟨q,n,c,(w.dark (by omega) (by omega) (by omega) (by omega)).2⟩
  have stop : ¬p.H i (j+1) := fun u =>
    ((w.h (by omega) (by omega) (by omega)).mp u).1 d
  have right : ¬p.E i (j+1) := fun u =>
    ((w.e (by omega) (by omega)).mp u).2.1 last
  have up : ¬p.E (i-1) (j+2) :=
    w.vanish (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [show j-i+2=j-(i-2) by omega]
  refine ⟨s.2.2.1,l.2.2.1,?_⟩
  rw [w.e (by omega) (by omega),show j+2-i=j-(i-2) by omega,
      show j+2-1=j+1 by omega]
  simp [stop,right,up]

#print axioms rise
end BCert.CrossLag
