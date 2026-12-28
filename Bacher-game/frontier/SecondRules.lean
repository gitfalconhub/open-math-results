/- A finite obstruction using only one-way consequences of the row laws. -/
namespace BCert.Second
structure Field where
  E : Nat → Nat → Prop
  H : Nat → Nat → Prop
  D : Nat → Nat → Prop

structure Laws (p : Field) : Prop where
  e : ∀ {i j}, 2 ≤ i → i<j →
    (p.E i j ↔ ¬p.E (i-1) j ∧ ¬p.E i (j-1) ∧ ¬p.E i (j-i) ∧ ¬p.H i (j-1))
  h : ∀ {i j}, 2 ≤ i → i<j →
    (p.H i j ↔ (j/i)%2=1 ∧ ¬p.D (i-1) j ∧ ¬p.H (i-1) j ∧ ¬p.H i (j-1) ∧ ¬p.E i j)
  ban : ∀ {i j}, 0<i → (j/i)%2=0 → ¬p.H i j

variable {p : Field} {i b y : Nat}

theorem div1 (hi : 0<i) (lo : i ≤ b) (hi' : b<2*i) : (b/i)%2=1 := by
  have eq : b/i=1 := by
    rw [Nat.div_eq_sub_div hi lo, Nat.div_eq_of_lt (by omega : b-i<i)]
  rw [eq]

theorem div2 (hi : 0<i) (lo : 2*i ≤ b) (hi' : b<3*i) : (b/i)%2=0 := by
  have eq : b/i=2 := by
    rw [Nat.div_eq_sub_div hi (by omega : i ≤ b),
      Nat.div_eq_sub_div hi (by omega : i ≤ b-i),
      Nat.div_eq_of_lt (by omega : b-i-i<i)]
  rw [eq]

/-- One falling pair with both lags zero forces a site two rows back. -/
theorem fall (l : Laws p) (hi : 9≤i) (lo : 2*i+2≤b) (up : b+3<3*i)
    (before : p.E i (b-2)) (off : ¬p.E i b)
    (a : ¬p.E i (b-i)) (b' : ¬p.E (i-1) (b-i)) :
    p.E (i-1) b ∧ p.E (i-2) (b-1) := by
  have z : ¬p.E i (b-1) := by
    intro h
    exact ((l.e (by omega) (by omega)).mp h).2.1 before
  have q : p.E (i-1) b := by
    apply Classical.byContradiction
    intro ne
    exact off ((l.e (by omega) (by omega)).mpr
      ⟨ne,z,a,l.ban (by omega) (div2 (by omega) (by omega) (by omega))⟩)
  refine ⟨q,?_⟩
  have no := ((l.e (by omega) (by omega)).mp q).2.1
  have r := ((l.e (by omega) (by omega)).mp before).1
  apply Classical.byContradiction
  intro ne
  rw [show i-2=i-1-1 by omega] at ne
  rw [show b-i=b-1-(i-1) by omega] at b'
  exact no ((l.e (by omega) (by omega)).mpr
    ⟨ne,r,b',l.ban (by omega) (div2 (by omega) (by omega) (by omega))⟩)

/-- The data at the two rows immediately before the second sample.
    All assumptions are discharged in the game application. -/
structure Inputs (p : Field) (i y : Nat) : Prop where
  a : ¬p.E i y
  b : ¬p.E i (y+4)
  c : ¬p.E (i-1) y
  d : ¬p.E (i-1) (y+2)
  e : ¬p.E (i-1) (y+4)
  f : ¬p.E (i-3) (y+2)
  g : ¬p.D (i-2) (y+2)
  h : ¬p.E (i-1) (y+1-(i-1))
  j : ¬p.E (i-2) (y+2-(i-2))

theorem noPattern (l : Laws p) (hi : 12≤i) (lo : i+2≤y) (up : y+7<2*i)
    (u : Inputs p i y) (a : p.E i (i+y-2)) (b : ¬p.E i (i+y))
    (c : p.E i (i+y+2)) (d : ¬p.E i (i+y+4)) : False := by
  obtain ⟨u1,v1⟩ := fall l (by omega : 9≤i) (by omega : 2*i+2≤i+y) (by omega) a b
    (by rw [show i+y-i=y by omega]; exact u.a)
    (by rw [show i+y-i=y by omega]; exact u.c)
  obtain ⟨_,v2⟩ := fall l (by omega : 9≤i) (by omega : 2*i+2≤i+y+4) (by omega)
    (by rwa [show i+y+4-2=i+y+2 by omega]) d
    (by rw [show i+y+4-i=y+4 by omega]; exact u.b)
    (by rw [show i+y+4-i=y+4 by omega]; exact u.e)
  have v3 := ((l.e (by omega) (by omega)).mp v1).2.2.1
  rw [show i+y-1-(i-2)=y+1 by omega] at v3
  have v4 := ((l.e (by omega) (by omega)).mp v2).2.1
  rw [show i+y+4-1-1=i+y+2 by omega] at v4
  have z := ((l.e (by omega) (by omega)).mp c).1
  have z1 : ¬p.E (i-1) (i+y+1) := by
    intro h
    exact ((l.e (by omega) (by omega)).mp h).2.1 u1
  have need : p.E (i-1) (y+3) := by
    apply Classical.byContradiction
    intro ne
    apply z
    rw [l.e (by omega) (by omega),show i-1-1=i-2 by omega,
      show i+y+2-(i-1)=y+3 by omega]
    exact ⟨v4,z1,ne,l.ban (by omega) (div2 (by omega) (by omega) (by omega))⟩
  have notH := ((l.e (by omega) (by omega)).mp need).2.2.2
  have u2 := ((l.e (by omega) (by omega)).mp u1).2.2.1
  rw [show i+y-(i-1)=y+1 by omega] at u2
  have hu : p.H (i-1) y := by
    apply Classical.byContradiction
    intro ne
    apply u2
    rw [l.e (by omega) (by omega),show i-1-1=i-2 by omega]
    exact ⟨v3,u.c,u.h,ne⟩
  have h1 : ¬p.H (i-1) (y+1) := by
    intro h
    exact ((l.h (by omega) (by omega)).mp h).2.2.2.1 hu
  have hv : p.H (i-2) (y+2) := by
    apply Classical.byContradiction
    intro ne
    rw [show y+3-1=y+2 by omega] at notH
    apply notH
    rw [l.h (by omega) (by omega),show i-1-1=i-2 by omega]
    exact ⟨div1 (by omega) (by omega) (by omega),u.g,ne,h1,u.d⟩
  obtain ⟨_,_,_,h',e'⟩ := (l.h (by omega) (by omega)).mp hv
  apply e'
  rw [l.e (by omega) (by omega), show i-2-1=i-3 by omega]
  exact ⟨u.f,v3,u.j,h'⟩

#print axioms noPattern
end BCert.Second
